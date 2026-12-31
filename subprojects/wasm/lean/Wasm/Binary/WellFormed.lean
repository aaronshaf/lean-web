import Wasm.Binary.Modules

/-!
# What is read is not longer than the source allows

The source says of its lists `syntax list(syntax X) = X*  -- if |X*| < $(2^32)`, and of names that their bytes are fewer than 2^32. The generated types have no
such condition, since it would be about values of the types that are being defined. `Module.WellFormed` says it of a module, at each place where the source has
a `list` or a `name`, and a module that is read from bytes has it: the number in front of a list has 32 bits (spec 016 FR2).
-/

namespace Wasm

/-- `syntax list(syntax X) = X*  -- if |X*| < $(2^32)` -/
def Short {α : Type} (xs : List α) : Prop := xs.length < 2 ^ 32

/-- `syntax name = char*  -- if |$utf8(char*)| < $(2^32)` -/
def Name.WellFormed (nm : Name) : Prop := Short (Spec.utf8 nm)

mutual
def TypeUse.WellFormed : TypeUse → Prop
  | .IDX _ | .REC _ => True
  | .DEF t _ => t.WellFormed
def HeapType.WellFormed : HeapType → Prop
  | .DEF t _ => t.WellFormed
  | _ => True
def ValType.WellFormed : ValType → Prop
  | .REF _ t => t.WellFormed
  | _ => True
def StorageType.WellFormed : StorageType → Prop
  | .REF _ t => t.WellFormed
  | _ => True
def FieldType.WellFormed : FieldType → Prop
  | .mk _ t => t.WellFormed
def CompType.WellFormed : CompType → Prop
  | .STRUCT ts => Short ts ∧ fieldsWellFormed ts
  | .ARRAY t => t.WellFormed
  | .FUNC ts us => (Short ts ∧ valuesWellFormed ts) ∧ Short us ∧ valuesWellFormed us
def SubType.WellFormed : SubType → Prop
  | .SUB _ us t => usesWellFormed us ∧ t.WellFormed
def RecType.WellFormed : RecType → Prop
  | .REC ts => Short ts ∧ subtypesWellFormed ts
def fieldsWellFormed : List FieldType → Prop
  | [] => True
  | t :: ts => t.WellFormed ∧ fieldsWellFormed ts
def valuesWellFormed : List ValType → Prop
  | [] => True
  | t :: ts => t.WellFormed ∧ valuesWellFormed ts
def usesWellFormed : List TypeUse → Prop
  | [] => True
  | t :: ts => t.WellFormed ∧ usesWellFormed ts
def subtypesWellFormed : List SubType → Prop
  | [] => True
  | t :: ts => t.WellFormed ∧ subtypesWellFormed ts
end

def BlockType.WellFormed : BlockType → Prop
  | .RESULT t? => ∀ t ∈ t?, t.WellFormed
  | .IDX _ => True

mutual
/-- Of an instruction that a module can have. -/
def Instr.WellFormed : Instr → Prop
  | .BLOCK t ins | .LOOP t ins => t.WellFormed ∧ instrsWellFormed ins
  | .IF_ELSE t ins others => t.WellFormed ∧ instrsWellFormed ins ∧ instrsWellFormed others
  | .TRY_TABLE t cs ins => t.WellFormed ∧ Short cs ∧ instrsWellFormed ins
  | .TRY t ins cs => t.WellFormed ∧ instrsWellFormed ins ∧ clausesWellFormed cs
  | .TRY_DELEGATE t ins _ => t.WellFormed ∧ instrsWellFormed ins
  | .SELECT ts? => ∀ ts ∈ ts?, valuesWellFormed ts
  | .BR_ON_CAST _ t u | .BR_ON_CAST_FAIL _ t u => t.heaptype.WellFormed ∧ u.heaptype.WellFormed
  | .CALL_REF t | .RETURN_CALL_REF t | .CALL_INDIRECT _ t | .RETURN_CALL_INDIRECT _ t => t.WellFormed
  | .REF_NULL t => t.WellFormed
  | .REF_TEST t | .REF_CAST t => t.heaptype.WellFormed
  | _ => True
def instrsWellFormed : List Instr → Prop
  | [] => True
  | v :: vs => v.WellFormed ∧ instrsWellFormed vs
def clausesWellFormed : List Clause → Prop
  | [] => True
  | .CATCH _ ins :: cs => instrsWellFormed ins ∧ clausesWellFormed cs
  | .CATCH_ALL ins :: cs => instrsWellFormed ins ∧ clausesWellFormed cs
end

def ExternType.WellFormed : ExternType → Prop
  | .TAG t | .FUNC t => t.WellFormed
  | .GLOBAL t => t.valtype.WellFormed
  | .MEM _ => True
  | .TABLE t => t.reftype.heaptype.WellFormed

/-- A list that is short, of what is so. -/
def All {α : Type} (P : α → Prop) (xs : List α) : Prop := Short xs ∧ ∀ x ∈ xs, P x

/-- `module`, with the conditions of the source on each `list` and `name` in it. -/
structure Module.WellFormed (m : Module) : Prop where
  types : All (·.rectype.WellFormed) m.types
  imports : All (fun i => i.name.WellFormed ∧ i.name_2.WellFormed ∧ i.externtype.WellFormed) m.imports
  tags : All (·.tagtype.WellFormed) m.tags
  globals : All (fun g => g.globaltype.valtype.WellFormed ∧ instrsWellFormed g.expr) m.globals
  mems : All (fun _ => True) m.mems
  tables : All (fun t => t.tabletype.reftype.heaptype.WellFormed ∧ instrsWellFormed t.expr) m.tables
  funcs : All (fun f => (∀ l ∈ f.locals, l.valtype.WellFormed) ∧ instrsWellFormed f.expr) m.funcs
  datas : All (fun d => match d.datamode with | .ACTIVE _ e => instrsWellFormed e | .PASSIVE => True) m.datas
  elems : All (fun e => e.reftype.heaptype.WellFormed ∧ (∀ x ∈ e.exprs, instrsWellFormed x) ∧
    match e.elemmode with | .ACTIVE _ x => instrsWellFormed x | _ => True) m.elems
  exports : All (·.name.WellFormed) m.exports

namespace Binary

/-! ## What the binary format has -/

/-- The number in front of a list has 32 bits. -/
theorem list_all {α : Type} {G : List Byte → α → Prop} {P : α → Prop} (h : ∀ bs v, G bs v → P v) {bs : List Byte} {vs : List α} (g : Spec.Blist G bs vs) :
    All P vs := by
  obtain ⟨_, many, same, each⟩ := g
  exact ⟨by unfold Short; rw [many]; exact BitVec.isLt _, of_zip same fun v bs hv => h bs v (each v bs hv)⟩

theorem section_all {α : Type} {G : List Byte → α → Prop} {P : α → Prop} (h : ∀ bs v, G bs v → P v) {N : Nat} {bs : List Byte} {vs : List α}
    (g : Spec.Bsection_ (Spec.Blist G) N bs vs) : All P vs := by
  cases g with
  | mk => exact ⟨Nat.two_pow_pos 32, nofun⟩
  | X _ _ _ g _ => exact list_all h g

theorem name_wf {bs : List Byte} {nm : Name} (g : Spec.Bname bs nm) : nm.WellFormed := by
  obtain ⟨g, rfl⟩ := g
  exact (list_all (P := fun _ => True) (fun _ _ _ => trivial) g).1

theorem heaptype_wf {bs : List Byte} {t : HeapType} (g : Spec.Bheaptype bs t) : t.WellFormed := by
  cases g with
  | absheaptype g => cases g <;> trivial
  | IDX => trivial

theorem reftype_wf {bs : List Byte} {t : RefType} (g : Spec.Breftype bs t) : t.heaptype.WellFormed := by
  cases g with
  | REF_NULL g | REF g => exact heaptype_wf g
  | REF_NULL_2 g => exact heaptype_wf (.absheaptype g)

theorem valtype_wf {bs : List Byte} {t : ValType} (g : Spec.Bvaltype bs t) : t.WellFormed := by
  cases g with
  | numtype g => cases g <;> trivial
  | vectype g => cases g; trivial
  | @reftype t _ g => cases t; exact reftype_wf g

theorem storagetype_wf {bs : List Byte} {t : StorageType} (g : Spec.Bstoragetype bs t) : t.WellFormed := by
  cases g with
  | packtype g => cases g <;> trivial
  | @valtype t _ g => have := valtype_wf g; cases t <;> exact this

theorem values_wf {ts : List ValType} (h : ∀ t ∈ ts, t.WellFormed) : valuesWellFormed ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h t (by simp), ih fun t ht => h t (by simp [ht])⟩

theorem fields_wf {ts : List FieldType} (h : ∀ t ∈ ts, t.WellFormed) : fieldsWellFormed ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h t (by simp), ih fun t ht => h t (by simp [ht])⟩

theorem uses_wf (xs : List TypeIdx) : usesWellFormed (xs.map TypeUse.IDX) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨trivial, ih⟩

theorem subtypes_wf {ts : List SubType} (h : ∀ t ∈ ts, t.WellFormed) : subtypesWellFormed ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h t (by simp), ih fun t ht => h t (by simp [ht])⟩

theorem instrs_wf {vs : List Instr} (h : ∀ v ∈ vs, v.WellFormed) : instrsWellFormed vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih => exact ⟨h v (by simp), ih fun v hv => h v (by simp [hv])⟩

theorem fieldtype_wf {bs : List Byte} {t : FieldType} (g : Spec.Bfieldtype bs t) : t.WellFormed := by cases g with | mk g => exact storagetype_wf g

theorem resulttype_wf {bs : List Byte} {ts : ResultType} (g : Spec.Bresulttype bs ts) : Short ts ∧ valuesWellFormed ts := by
  obtain ⟨g⟩ := g
  have := list_all (fun _ _ g => valtype_wf g) g
  exact ⟨this.1, values_wf this.2⟩

theorem comptype_wf {bs : List Byte} {t : CompType} (g : Spec.Bcomptype bs t) : t.WellFormed := by
  cases g with
  | ARRAY g => exact fieldtype_wf g
  | STRUCT g => have := list_all (fun _ _ g => fieldtype_wf g) g; exact ⟨this.1, fields_wf this.2⟩
  | FUNC g_1 g_2 => exact ⟨resulttype_wf g_1, resulttype_wf g_2⟩

theorem subtype_wf {bs : List Byte} {t : SubType} (g : Spec.Bsubtype bs t) : t.WellFormed := by
  cases g with
  | SUB_FINAL_IDX _ g | SUB_IDX _ g => exact ⟨uses_wf _, comptype_wf g⟩
  | SUB_FINAL g => exact ⟨trivial, comptype_wf g⟩

theorem rectype_wf {bs : List Byte} {t : RecType} (g : Spec.Brectype bs t) : t.WellFormed := by
  cases g with
  | REC g => have := list_all (fun _ _ g => subtype_wf g) g; exact ⟨this.1, subtypes_wf this.2⟩
  | REC_2 g => exact ⟨show 1 < 2 ^ 32 by decide, subtype_wf g, trivial⟩

theorem blocktype_wf {bs : List Byte} {t : BlockType} (g : Spec.Bblocktype bs t) : t.WellFormed := by
  cases g with
  | RESULT => nofun
  | RESULT_2 g => intro t ht; cases ht; exact valtype_wf g
  | IDX => trivial

theorem tagged_wf {inss : List (List Instr)} {xs : List TagIdx} {bsss : List (List (List Byte))} {last : List Clause} (same : inss.length = bsss.length)
    (each : ∀ ins bss, (ins, bss) ∈ List.zip inss bsss → ins.length = bss.length)
    (h : ∀ ins bss, (ins, bss) ∈ List.zip inss bsss → ∀ v bs, (v, bs) ∈ List.zip ins bss → v.WellFormed) (behind : clausesWellFormed last) :
    clausesWellFormed (((List.zip inss xs).map fun (ins, x) => Clause.CATCH x ins) ++ last) := by
  induction inss generalizing xs bsss with
  | nil => simpa using behind
  | cons ins inss ih => cases xs with
    | nil => simpa using behind
    | cons x xs => cases bsss with
      | nil => cases same
      | cons bss bsss =>
        simp only [List.zip_cons_cons, List.map_cons, List.cons_append, clausesWellFormed]
        exact ⟨instrs_wf (of_zip (each ins bss (by simp)) (h ins bss (by simp))),
          ih (by simpa using same) (fun i b m => each i b (by simp [m])) fun i b m => h i b (by simp [m])⟩

theorem instr_wf {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : v.WellFormed := by
  induction g with
  | TRY_DELEGATE t same _ _ ih => exact ⟨blocktype_wf t, instrs_wf (of_zip same ih)⟩
  | TRY_CATCH t same _ _ _ s _ e _ ih ih' =>
    exact ⟨blocktype_wf t, instrs_wf (of_zip same ih), by simpa using tagged_wf (last := []) s e ih' trivial⟩
  | TRY_CATCH_CATCH_ALL t same _ _ _ s _ e _ s' _ ih ih' ih'' =>
    exact ⟨blocktype_wf t, instrs_wf (of_zip same ih), tagged_wf s e ih' ⟨instrs_wf (of_zip s' ih''), trivial⟩⟩
  | BLOCK t same _ ih | LOOP t same _ ih => exact ⟨blocktype_wf t, instrs_wf (of_zip same ih)⟩
  | IF_ELSE t same _ ih => exact ⟨blocktype_wf t, instrs_wf (of_zip same ih), trivial⟩
  | IF_ELSE_2 t same _ same' _ ih ih' => exact ⟨blocktype_wf t, instrs_wf (of_zip same ih), instrs_wf (of_zip same' ih')⟩
  | TRY_TABLE t cs same _ ih => exact ⟨blocktype_wf t, (list_all (P := fun _ => True) (fun _ _ _ => trivial) cs).1, instrs_wf (of_zip same ih)⟩
  | SELECT_2 g => intro ts hts; cases hts; exact values_wf (list_all (fun _ _ g => valtype_wf g) g).2
  | SELECT => nofun
  | BR_ON_CAST_REF_REF _ _ _ g_1 g_2 | BR_ON_CAST_FAIL_REF_REF _ _ _ g_1 g_2 => exact ⟨heaptype_wf g_1, heaptype_wf g_2⟩
  | REF_NULL g => exact heaptype_wf g
  | REF_TEST_REF _ g | REF_TEST_REF_NULL _ g | REF_CAST_REF _ g | REF_CAST_REF_NULL _ g => exact heaptype_wf g
  | _ => trivial

theorem expr_wf {bs : List Byte} {e : Expr} (g : Spec.Bexpr bs e) : instrsWellFormed e := by
  obtain ⟨same, each⟩ := g
  exact instrs_wf (of_zip same fun v bs h => instr_wf (each v bs h))

theorem functions_all {P : Func → Prop} {xs : List TypeIdx} {cs : List Code} (h : ∀ c ∈ cs, ∀ x, P (.FUNC x c.1 c.2)) : ∀ f ∈ functionsOf xs cs, P f := by
  induction cs generalizing xs with
  | nil => cases xs <;> nofun
  | cons c cs ih => cases xs with
    | nil => nofun
    | cons x xs =>
      intro f hf
      rcases List.mem_cons.mp (show f ∈ _ :: _ from hf) with rfl | hf
      · exact h c (by simp) x
      · exact ih (fun c hc => h c (by simp [hc])) f hf

/-- spec 016 FR2: "with the module they give": what is read from bytes meets the conditions that the source has on the length of each list and each name. The one list that can be
longer is that of imports, where each entry of the section can have several. -/
theorem module_wf {bs : List Byte} {m : Module} (g : Spec.Bmodule_ (Imports false) bs m) : m.WellFormed := by
  obtain ⟨rest, c, rfl, s, e⟩ := sections_of_module g
  unfold parts importPart at s
  simp only [Bool.false_eq_true, ite_false] at s
  obtain ⟨_, _, _, types, _, _, _, g_1, s_1, h_1⟩ := s.cons_inv
  obtain ⟨_, _, _, imports, _, _, _, g_2, s_2, h_2⟩ := s_1.cons_inv
  obtain ⟨_, _, _, typeidxs, _, _, _, g_3, s_3, h_3⟩ := s_2.cons_inv
  obtain ⟨_, _, _, tables, _, _, _, g_4, s_4, h_4⟩ := s_3.cons_inv
  obtain ⟨_, _, _, mems, _, _, _, g_5, s_5, h_5⟩ := s_4.cons_inv
  obtain ⟨_, _, _, tags, _, _, _, g_6, s_6, h_6⟩ := s_5.cons_inv
  obtain ⟨_, _, _, globals, _, _, _, g_7, s_7, h_7⟩ := s_6.cons_inv
  obtain ⟨_, _, _, exports, _, _, _, g_8, s_8, h_8⟩ := s_7.cons_inv
  obtain ⟨_, _, _, starts, _, _, _, g_9, s_9, h_9⟩ := s_8.cons_inv
  obtain ⟨_, _, _, elems, _, _, _, g_10, s_10, h_10⟩ := s_9.cons_inv
  obtain ⟨_, _, _, counts, _, _, _, g_11, s_11, h_11⟩ := s_10.cons_inv
  obtain ⟨_, _, _, ws, _, _, _, g_12, s_12, h_12⟩ := s_11.cons_inv
  obtain ⟨_, _, _, datas, _, _, _, g_13, s_13, h_13⟩ := s_12.cons_inv
  obtain ⟨_, _, _, h_14⟩ := s_13.nil_inv
  subst h_1 h_2 h_3 h_4 h_5 h_6 h_7 h_8 h_9 h_10 h_11 h_12 h_13 h_14
  obtain ⟨length, _, _, rfl⟩ := Contents.module_iff.mp e
  replace length : typeidxs.length = ws.length := length
  have codes : ∀ c ∈ ws.map Written.code, (∀ l ∈ c.1, l.valtype.WellFormed) ∧ instrsWellFormed c.2 :=
    (section_all (P := fun c : Code => (∀ l ∈ c.1, l.valtype.WellFormed) ∧ instrsWellFormed c.2) (fun bs c g => by
      obtain ⟨_, ⟨g_1, g_2, _⟩, _⟩ := g
      refine ⟨fun l hl => ?_, expr_wf g_2⟩
      rw [Numbers.concat_eq] at hl
      obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp hl
      refine (list_all (P := fun ls : List Local => ∀ l ∈ ls, l.valtype.WellFormed) (fun bs ls g => ?_) g_1).2 ls hls l hl
      obtain ⟨_, g⟩ := g
      intro l hl
      rw [List.eq_of_mem_replicate hl]
      exact valtype_wf g) (section_codes.mpr ⟨ws, g_12, rfl⟩)).2
  refine ⟨section_all (fun _ _ g => ?_) g_1, section_all (fun _ _ g => ?_) g_2, section_all (fun _ _ g => ?_) g_6, section_all (fun _ _ g => ?_) g_7,
    section_all (fun _ _ _ => trivial) g_5, section_all (fun _ _ g => ?_) g_4, ⟨?_, functions_all fun c hc _ => codes c hc⟩, section_all (fun _ _ g => ?_) g_13,
    section_all (fun _ _ g => ?_) g_10, section_all (fun _ _ g => ?_) g_8⟩
  · obtain ⟨g⟩ := g; exact rectype_wf g
  · obtain ⟨g_1, g_2, g⟩ := g
    refine ⟨name_wf g_1, name_wf g_2, ?_⟩
    cases g with
    | FUNC_IDX => trivial
    | TABLE g => obtain ⟨g, _⟩ := g; exact reftype_wf g
    | MEM => trivial
    | GLOBAL g => obtain ⟨g, _⟩ := g; exact valtype_wf g
    | TAG g => obtain ⟨g⟩ := g; trivial
  · obtain ⟨g⟩ := g; obtain ⟨g⟩ := g; trivial
  · obtain ⟨g, g'⟩ := g; obtain ⟨g, _⟩ := g; exact ⟨valtype_wf g, expr_wf g'⟩
  · cases g with
    | TABLE_REF_NULL g e => obtain ⟨g, _⟩ := g; cases e; exact ⟨reftype_wf g, reftype_wf g, trivial⟩
    | TABLE g g' => obtain ⟨g, _⟩ := g; exact ⟨reftype_wf g, expr_wf g'⟩
  · have := (section_all (P := fun _ => True) (fun _ _ _ => trivial) g_3).1
    show (List.zipWith _ typeidxs (ws.map Written.code)).length < 2 ^ 32
    rw [List.length_zipWith]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) this
  · cases g with
    | DATA_ACTIVE_0 _ g _ | DATA_ACTIVE _ _ g _ => exact expr_wf g
    | DATA_PASSIVE => trivial
  · have refs : ∀ {es : List Expr} {ys : List FuncIdx}, es.length = ys.length → (∀ e y, (e, y) ∈ List.zip es ys → e = [Instr.REF_FUNC y]) → ∀ e ∈ es, instrsWellFormed e := by
      intro es ys same each e he
      rw [functions_iff.mp ⟨same, each⟩] at he
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp he
      exact ⟨trivial, trivial⟩
    cases g with
    | ELEM_REF_FUNC_ACTIVE_0 _ g _ same each => exact ⟨trivial, refs same each, expr_wf g⟩
    | ELEM_PASSIVE _ g _ same each | ELEM_DECLARE _ g _ same each => cases g; exact ⟨trivial, refs same each, trivial⟩
    | ELEM_ACTIVE _ _ g g' _ same each => cases g'; exact ⟨trivial, refs same each, expr_wf g⟩
    | ELEM_REF_NULL_FUNC_ACTIVE_0 _ g gs => exact ⟨trivial, (list_all (fun _ _ g => expr_wf g) gs).2, expr_wf g⟩
    | ELEM_PASSIVE_2 _ g gs | ELEM_DECLARE_2 _ g gs => exact ⟨reftype_wf g, (list_all (fun _ _ g => expr_wf g) gs).2, trivial⟩
    | ELEM_ACTIVE_2 _ _ g g' gs => exact ⟨reftype_wf g', (list_all (fun _ _ g => expr_wf g) gs).2, expr_wf g⟩
  · obtain ⟨g, _⟩ := g; exact name_wf g

/-- spec 016 FR2: the same, of what `decode` gives without the compact import sections. -/
theorem decode_wf {a : ByteArray} {limits : Limits} {f : Features} {m : Module} (short : f.compactImports = false) (h : decode a limits f = .ok m) : m.WellFormed :=
  module_wf (by have := (decode_within.mp h).1.1; rw [short] at this; exact this)

end Binary
end Wasm
