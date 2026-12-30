import Wasm.Binary.Instructions

/-!
# Which functions name a data segment

A module without a section that counts its data segments must have no function that names one. The source says so with `$dataidx_funcs`, which
collects every index of every kind. What runs only looks for an instruction with such an index, in a loop over each list (spec 016 FR2).
-/

namespace Wasm.Binary

mutual
/-- Whether an instruction, or one in it, names a data segment. -/
def usesData : Instr → Bool
  | .BLOCK _ ins => anyUsesData ins
  | .LOOP _ ins => anyUsesData ins
  | .TRY_TABLE _ _ ins => anyUsesData ins
  | .IF_ELSE _ ins others => anyUsesData ins || anyUsesData others
  | .MEMORY_INIT _ _ => true
  | .DATA_DROP _ => true
  | .ARRAY_NEW_DATA _ _ => true
  | .ARRAY_INIT_DATA _ _ => true
  | _ => false
def anyUsesData : List Instr → Bool
  | [] => false
  | v :: vs => usesData v || anyUsesData vs
end

mutual
/-- Whether an instruction and all in it are of a module, and not of a run. -/
def isStatic : Instr → Bool
  | .BLOCK _ ins => allAreStatic ins
  | .LOOP _ ins => allAreStatic ins
  | .TRY_TABLE _ _ ins => allAreStatic ins
  | .IF_ELSE _ ins others => allAreStatic ins && allAreStatic others
  | .REF_I31_NUM _ | .REF_NULL_ADDR | .REF_STRUCT_ADDR _ | .REF_ARRAY_ADDR _ | .REF_FUNC_ADDR _ | .REF_EXN_ADDR _ | .REF_HOST_ADDR _ => false
  | .REF_EXTERN _ | .LABEL _ _ _ | .FRAME _ _ _ | .HANDLER _ _ _ | .TRAP => false
  | _ => true
def allAreStatic : List Instr → Bool
  | [] => true
  | v :: vs => isStatic v && allAreStatic vs
end

/-! ## Types name no data segment -/

theorem datas_append (f g : Free) : (f ++ g).DATAS = f.DATAS ++ g.DATAS := rfl

theorem datas_list (fs : List Free) : (Spec.free_list fs).DATAS = fs.flatMap (·.DATAS) := by
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [Spec.free_list, datas_append, ih, List.flatMap_cons]

mutual
theorem heaptype_datas (t : HeapType) : (Spec.free_heaptype t).DATAS = [] := by
  cases t <;> first | rfl | (simp only [Spec.free_heaptype]; exact rectype_datas _)
termination_by sizeOf t
theorem typeuse_datas (t : TypeUse) : (Spec.free_typeuse t).DATAS = [] := by
  cases t <;> first | rfl | (simp only [Spec.free_typeuse]; exact rectype_datas _)
termination_by sizeOf t
theorem valtype_datas (t : ValType) : (Spec.free_valtype t).DATAS = [] := by
  cases t <;> first | rfl | (simp only [Spec.free_valtype]; exact heaptype_datas _)
termination_by sizeOf t
theorem storagetype_datas (t : StorageType) : (Spec.free_storagetype t).DATAS = [] := by
  cases t <;> first | rfl | (simp only [Spec.free_storagetype]; exact heaptype_datas _)
termination_by sizeOf t
theorem fieldtype_datas (t : FieldType) : (Spec.free_fieldtype t).DATAS = [] := by
  cases t; simp only [Spec.free_fieldtype]; exact storagetype_datas _
termination_by sizeOf t
theorem comptype_datas (t : CompType) : (Spec.free_comptype t).DATAS = [] := by
  cases t with
  | STRUCT ts => simp only [Spec.free_comptype]; exact fieldtypes_datas ts
  | ARRAY t => simp only [Spec.free_comptype]; exact fieldtype_datas t
  | FUNC ts us => simp only [Spec.free_comptype, datas_append]; rw [valtypes_datas ts, valtypes_datas us]; rfl
termination_by sizeOf t
theorem subtype_datas (t : SubType) : (Spec.free_subtype t).DATAS = [] := by
  cases t with
  | SUB f us c => simp only [Spec.free_subtype, datas_append]; rw [typeuses_datas us, comptype_datas c]; rfl
termination_by sizeOf t
theorem rectype_datas (t : RecType) : (Spec.free_rectype t).DATAS = [] := by
  cases t with
  | REC ts => simp only [Spec.free_rectype]; exact subtypes_datas ts
termination_by sizeOf t
theorem fieldtypes_datas (ts : List FieldType) : (Spec.free_list (Spec.free_fieldtype_each ts)).DATAS = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [Spec.free_fieldtype_each, Spec.free_list, datas_append]; rw [fieldtype_datas t, fieldtypes_datas ts]; rfl
termination_by sizeOf ts
theorem subtypes_datas (ts : List SubType) : (Spec.free_list (Spec.free_subtype_each ts)).DATAS = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [Spec.free_subtype_each, Spec.free_list, datas_append]; rw [subtype_datas t, subtypes_datas ts]; rfl
termination_by sizeOf ts
theorem typeuses_datas (ts : List TypeUse) : (Spec.free_list (Spec.free_typeuse_each ts)).DATAS = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [Spec.free_typeuse_each, Spec.free_list, datas_append]; rw [typeuse_datas t, typeuses_datas ts]; rfl
termination_by sizeOf ts
theorem valtypes_datas (ts : List ValType) : (Spec.free_list (Spec.free_valtype_each ts)).DATAS = [] := by
  cases ts with
  | nil => rfl
  | cons t ts => simp only [Spec.free_valtype_each, Spec.free_list, datas_append]; rw [valtype_datas t, valtypes_datas ts]; rfl
termination_by sizeOf ts
end

theorem reftype_datas (t : RefType) : (Spec.free_reftype t).DATAS = [] := by cases t; exact heaptype_datas _
theorem lanetype_datas (t : LaneType) : (Spec.free_lanetype t).DATAS = [] := by cases t <;> rfl
theorem shape_datas (s : Shape) : (Spec.free_shape s).DATAS = [] := by cases s; exact lanetype_datas _
theorem blocktype_datas (t : BlockType) : (Spec.free_blocktype t).DATAS = [] := by
  cases t with
  | RESULT t? => cases t? with
    | none => rfl
    | some t => exact valtype_datas t
  | IDX => rfl
theorem catch_datas (c : Catch) : (Spec.free_catch c).DATAS = [] := by cases c <;> rfl
theorem local_datas (l : Local) : (Spec.free_local l).DATAS = [] := by cases l; exact valtype_datas _

theorem list_datas {α : Type} {f : α → Free} (h : ∀ v, (f v).DATAS = []) (vs : List α) : (Spec.free_list (vs.map f)).DATAS = [] := by
  rw [datas_list, List.flatMap_eq_nil_iff]
  rintro g hg
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
  exact h v

/-! ## Instructions -/

/-- Labels can always be shifted: 0 is left out, and every other index has one before it. -/
theorem shift_is_there (ls : List LabelIdx) : ∃ ls', Spec.shift_labelidxs ls = some ls' := by
  induction ls with
  | nil => exact ⟨[], rfl⟩
  | cons l ls ih =>
    obtain ⟨ls', e⟩ := ih
    rw [Spec.shift_labelidxs]
    split
    · exact ⟨ls', e⟩
    · next h =>
      have := l.isLt
      rw [ite_eq_left (by omega)]
      have : uN.mk? 32 (l.toNat - 1) = some (BitVec.ofNat 32 (l.toNat - 1)) := uN.mk?_eq_some.mpr (toNat_small (by omega))
      exact ⟨_, by rw [this, e]; rfl⟩

mutual
/-- The source collects the indices of every instruction of a module, and there is one of a data segment exactly where `usesData` says so. -/
theorem free_static (v : Instr) (h : isStatic v = true) : ∃ f, Spec.free_instr v = some f ∧ (f.DATAS = [] ↔ usesData v = false) := by
  cases v with
  | BLOCK t ins | LOOP t ins =>
    obtain ⟨fs, e, same⟩ := frees_static ins (by simpa only [isStatic] using h)
    obtain ⟨ls, e'⟩ := shift_is_there (Spec.free_list fs).LABELS
    refine ⟨_, by simp only [Spec.free_instr, e, Option.bind_eq_bind, Option.bind_some, e']; rfl, ?_⟩
    simpa only [usesData, datas_append, blocktype_datas, List.nil_append] using same
  | TRY_TABLE t cs ins =>
    obtain ⟨fs, e, same⟩ := frees_static ins (by simpa only [isStatic] using h)
    obtain ⟨ls, e'⟩ := shift_is_there (Spec.free_list fs).LABELS
    refine ⟨_, by simp only [Spec.free_instr, e, Option.bind_eq_bind, Option.bind_some, e']; rfl, ?_⟩
    simpa only [usesData, datas_append, blocktype_datas, list_datas catch_datas, List.nil_append] using same
  | IF_ELSE t ins others =>
    obtain ⟨h_1, h_2⟩ : allAreStatic ins = true ∧ allAreStatic others = true := by simpa only [isStatic, Bool.and_eq_true] using h
    obtain ⟨fs_1, e_1, same_1⟩ := frees_static ins h_1
    obtain ⟨ls_1, e_1'⟩ := shift_is_there (Spec.free_list fs_1).LABELS
    obtain ⟨fs_2, e_2, same_2⟩ := frees_static others h_2
    obtain ⟨ls_2, e_2'⟩ := shift_is_there (Spec.free_list fs_2).LABELS
    refine ⟨_, by simp only [Spec.free_instr, e_1, e_2, Option.bind_eq_bind, Option.bind_some, e_1', e_2']; rfl, ?_⟩
    simp only [usesData, datas_append, blocktype_datas, List.nil_append, List.append_eq_nil_iff, same_1, same_2, Bool.or_eq_false_iff]
  | SELECT ts? =>
    refine ⟨_, rfl, iff_of_true ?_ rfl⟩
    cases ts? with
    | none => rfl
    | some ts => exact list_datas valtype_datas ts
  | BR_TABLE ls l => exact ⟨_, rfl, iff_of_true (by rw [datas_append, list_datas (fun _ => rfl)]; rfl) rfl⟩
  | MEMORY_INIT | DATA_DROP | ARRAY_NEW_DATA | ARRAY_INIT_DATA => exact ⟨_, rfl, iff_of_false nofun nofun⟩
  | REF_I31_NUM | REF_NULL_ADDR | REF_STRUCT_ADDR | REF_ARRAY_ADDR | REF_FUNC_ADDR | REF_EXN_ADDR | REF_HOST_ADDR => exact absurd h nofun
  | REF_EXTERN | LABEL | FRAME | HANDLER | TRAP => exact absurd h nofun
  | _ => exact ⟨_, rfl, iff_of_true (by first | rfl | simp only [datas_append, reftype_datas, shape_datas, heaptype_datas, typeuse_datas] <;> rfl) rfl⟩
termination_by sizeOf v
theorem frees_static (vs : List Instr) (h : allAreStatic vs = true) :
    ∃ fs, Spec.free_instr_each vs = some fs ∧ ((Spec.free_list fs).DATAS = [] ↔ anyUsesData vs = false) := by
  cases vs with
  | nil => exact ⟨[], rfl, iff_of_true rfl rfl⟩
  | cons v vs =>
    obtain ⟨h_1, h_2⟩ : isStatic v = true ∧ allAreStatic vs = true := by simpa only [allAreStatic, Bool.and_eq_true] using h
    obtain ⟨f, e, same⟩ := free_static v h_1
    obtain ⟨fs, e', same'⟩ := frees_static vs h_2
    refine ⟨f :: fs, by simp only [Spec.free_instr_each, e, e', Option.bind_some], ?_⟩
    simp only [Spec.free_list, datas_append, List.append_eq_nil_iff, anyUsesData, Bool.or_eq_false_iff, same, same']
termination_by sizeOf vs
end

theorem free_each (vs : List Instr) : (vs.mapM fun v => Spec.free_instr v) = Spec.free_instr_each vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [List.mapM_cons, ih]; rfl

/-! ## Functions -/

theorem func_datas (f : Func) (h : allAreStatic f.expr = true) : ∃ g, Spec.free_func f = some g ∧ (g.DATAS = [] ↔ anyUsesData f.expr = false) := by
  obtain ⟨x, ls, e⟩ := f
  obtain ⟨fs, each, same⟩ := frees_static e h
  obtain ⟨ls', shifted⟩ := shift_is_there (Spec.free_list fs).LABELS
  have block : Spec.free_block e = some { (Spec.free_list fs) with LABELS := ls' } := by
    unfold Spec.free_block
    rw [free_each, each]
    simp only [Option.bind_eq_bind, Option.bind_some, shifted]
  refine ⟨_, by simp only [Spec.free_func, block, Option.bind_eq_bind, Option.bind_some]; rfl, ?_⟩
  simpa only [datas_append, list_datas local_datas, List.append_nil, List.nil_append, show (Spec.free_typeidx x).DATAS = [] from rfl] using same

/-- spec 016 FR2: "the data count section": the source's list of data indices is there, and empty exactly where no function names a segment. -/
theorem dataidx_funcs_iff (fs : List Func) (h : ∀ f ∈ fs, allAreStatic f.expr = true) :
    ∃ ds, Spec.dataidx_funcs fs = some ds ∧ (ds = [] ↔ fs.any (fun f => anyUsesData f.expr) = false) := by
  have all : ∃ gs, (fs.mapM fun f => Spec.free_func f) = some gs ∧ ((Spec.free_list gs).DATAS = [] ↔ fs.any (fun f => anyUsesData f.expr) = false) := by
    induction fs with
    | nil => exact ⟨[], rfl, iff_of_true rfl rfl⟩
    | cons f fs ih =>
      obtain ⟨g, e, same⟩ := func_datas f (h f (by simp))
      obtain ⟨gs, e', same'⟩ := ih fun f hf => h f (by simp [hf])
      refine ⟨g :: gs, by rw [List.mapM_cons, e, e']; rfl, ?_⟩
      simp only [Spec.free_list, datas_append, List.append_eq_nil_iff, List.any_cons, Bool.or_eq_false_iff, same, same']
  obtain ⟨gs, e, same⟩ := all
  exact ⟨_, by unfold Spec.dataidx_funcs; rw [e]; rfl, same⟩

/-! ## What the grammar derives is of a module -/

theorem all_static {vs : List Instr} (h : ∀ v ∈ vs, isStatic v = true) : allAreStatic vs = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih => rw [allAreStatic, h v (by simp), ih fun v hv => h v (by simp [hv])]; rfl

theorem static_of_zip {vs : List Instr} {bss : List (List Byte)} (same : vs.length = bss.length)
    (h : ∀ v bs, (v, bs) ∈ List.zip vs bss → isStatic v = true) : allAreStatic vs = true := by
  refine all_static fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  exact h _ (bss[i]'(by omega)) (List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip]; omega, by simp⟩)

/-- The binary format has no instruction that only a run has. -/
theorem instr_is_static {bs : List Byte} {v : Instr} (g : Spec.Binstr bs v) : isStatic v = true := by
  induction g with
  | BLOCK _ same _ ih | LOOP _ same _ ih | TRY_TABLE _ _ same _ ih => simp only [isStatic]; exact static_of_zip same ih
  | IF_ELSE _ same _ ih => simp only [isStatic, Bool.and_eq_true]; exact ⟨static_of_zip same ih, rfl⟩
  | IF_ELSE_2 _ same _ same' _ ih ih' => simp only [isStatic, Bool.and_eq_true]; exact ⟨static_of_zip same ih, static_of_zip same' ih'⟩
  | _ => rfl

theorem expr_is_static {bs : List Byte} {e : Expr} (g : Spec.Bexpr bs e) : allAreStatic e = true := by
  obtain ⟨same, each⟩ := g
  exact static_of_zip same fun v bs h => instr_is_static (each v bs h)

end Wasm.Binary
