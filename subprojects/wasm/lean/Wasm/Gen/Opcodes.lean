import Wasm.Binary.Operands

/-!
The instructions of the binary format, by their first byte and by the number behind it: how their operands are read, and that none is missing.
Generated from the productions of `Binstr` in the WebAssembly specification. Do not edit.
-/

set_option maxRecDepth 4000

namespace Wasm.Binary

/-- The instructions behind 0xFB, by the number that follows it. -/
def rows_FB : List (Numbered 0xFB) := [
  .four (f := fun t l ht_1 ht_2 => .BR_ON_CAST l (.REF t.1 ht_1) (.REF t.2 ht_2)) 24 Bcastop Blabelidx Bheaptype Bheaptype fun g_0 (g_1 : Spec.Bcastop _ (_, _)) g_2 g_3 g_4 => .BR_ON_CAST_REF_REF g_0 g_1 g_2 g_3 g_4,
  .four (f := fun t l ht_1 ht_2 => .BR_ON_CAST_FAIL l (.REF t.1 ht_1) (.REF t.2 ht_2)) 25 Bcastop Blabelidx Bheaptype Bheaptype fun g_0 (g_1 : Spec.Bcastop _ (_, _)) g_2 g_3 g_4 => .BR_ON_CAST_FAIL_REF_REF g_0 g_1 g_2 g_3 g_4,
  .one 20 Bheaptype fun g_0 g_1 => .REF_TEST_REF g_0 g_1,
  .one 21 Bheaptype fun g_0 g_1 => .REF_TEST_REF_NULL g_0 g_1,
  .one 22 Bheaptype fun g_0 g_1 => .REF_CAST_REF g_0 g_1,
  .one 23 Bheaptype fun g_0 g_1 => .REF_CAST_REF_NULL g_0 g_1,
  .one 0 Btypeidx fun g_0 g_1 => .STRUCT_NEW g_0 g_1,
  .one 1 Btypeidx fun g_0 g_1 => .STRUCT_NEW_DEFAULT g_0 g_1,
  .two 2 Btypeidx Bfieldidx fun g_0 g_1 g_2 => .STRUCT_GET g_0 g_1 g_2,
  .two 3 Btypeidx Bfieldidx fun g_0 g_1 g_2 => .STRUCT_GET_S g_0 g_1 g_2,
  .two 4 Btypeidx Bfieldidx fun g_0 g_1 g_2 => .STRUCT_GET_U g_0 g_1 g_2,
  .two 5 Btypeidx Bfieldidx fun g_0 g_1 g_2 => .STRUCT_SET g_0 g_1 g_2,
  .one 6 Btypeidx fun g_0 g_1 => .ARRAY_NEW g_0 g_1,
  .one 7 Btypeidx fun g_0 g_1 => .ARRAY_NEW_DEFAULT g_0 g_1,
  .two 8 Btypeidx Bu32 fun g_0 g_1 g_2 => .ARRAY_NEW_FIXED g_0 g_1 g_2,
  .two 9 Btypeidx Bdataidx fun g_0 g_1 g_2 => .ARRAY_NEW_DATA g_0 g_1 g_2,
  .two 10 Btypeidx Belemidx fun g_0 g_1 g_2 => .ARRAY_NEW_ELEM g_0 g_1 g_2,
  .one 11 Btypeidx fun g_0 g_1 => .ARRAY_GET g_0 g_1,
  .one 12 Btypeidx fun g_0 g_1 => .ARRAY_GET_S g_0 g_1,
  .one 13 Btypeidx fun g_0 g_1 => .ARRAY_GET_U g_0 g_1,
  .one 14 Btypeidx fun g_0 g_1 => .ARRAY_SET g_0 g_1,
  .alone 15 fun g_0 => .ARRAY_LEN g_0,
  .one 16 Btypeidx fun g_0 g_1 => .ARRAY_FILL g_0 g_1,
  .two 17 Btypeidx Btypeidx fun g_0 g_1 g_2 => .ARRAY_COPY g_0 g_1 g_2,
  .two 18 Btypeidx Bdataidx fun g_0 g_1 g_2 => .ARRAY_INIT_DATA g_0 g_1 g_2,
  .two 19 Btypeidx Belemidx fun g_0 g_1 g_2 => .ARRAY_INIT_ELEM g_0 g_1 g_2,
  .alone 26 fun g_0 => .ANY_CONVERT_EXTERN g_0,
  .alone 27 fun g_0 => .EXTERN_CONVERT_ANY g_0,
  .alone 28 fun g_0 => .REF_I31 g_0,
  .alone 29 fun g_0 => .I31_GET_S g_0,
  .alone 30 fun g_0 => .I31_GET_U g_0]

/-- spec 016 FR2: none is missing. -/
theorem complete_FB : Numbered.Complete rows_FB := by
  intro bs v g
  cases g with
  | BR_ON_CAST_REF_REF g_0 g_1 g_2 g_3 g_4 => exact Numbered.Complete.intro (by simp) g_0 rfl ⟨_, _, _, _, _, _, _, _, rfl, g_1, g_2, g_3, g_4, rfl⟩
  | BR_ON_CAST_FAIL_REF_REF g_0 g_1 g_2 g_3 g_4 => exact Numbered.Complete.intro (by simp) g_0 rfl ⟨_, _, _, _, _, _, _, _, rfl, g_1, g_2, g_3, g_4, rfl⟩
  | REF_TEST_REF g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | REF_TEST_REF_NULL g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | REF_CAST_REF g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | REF_CAST_REF_NULL g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | STRUCT_NEW g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | STRUCT_NEW_DEFAULT g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | STRUCT_GET g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | STRUCT_GET_S g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | STRUCT_GET_U g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | STRUCT_SET g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_NEW g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_NEW_DEFAULT g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_NEW_FIXED g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_NEW_DATA g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_NEW_ELEM g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_GET g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_GET_S g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_GET_U g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_SET g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_LEN g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | ARRAY_FILL g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ARRAY_COPY g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_INIT_DATA g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ARRAY_INIT_ELEM g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ANY_CONVERT_EXTERN g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | EXTERN_CONVERT_ANY g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | REF_I31 g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | I31_GET_S g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | I31_GET_U g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩

/-- The instructions behind 0xFC, by the number that follows it. -/
def rows_FC : List (Numbered 0xFC) := [
  .two 12 Belemidx Btableidx fun g_0 g_1 g_2 => .TABLE_INIT g_0 g_1 g_2,
  .one 13 Belemidx fun g_0 g_1 => .ELEM_DROP g_0 g_1,
  .two 14 Btableidx Btableidx fun g_0 g_1 g_2 => .TABLE_COPY g_0 g_1 g_2,
  .one 15 Btableidx fun g_0 g_1 => .TABLE_GROW g_0 g_1,
  .one 16 Btableidx fun g_0 g_1 => .TABLE_SIZE g_0 g_1,
  .one 17 Btableidx fun g_0 g_1 => .TABLE_FILL g_0 g_1,
  .two 8 Bdataidx Bmemidx fun g_0 g_1 g_2 => .MEMORY_INIT g_0 g_1 g_2,
  .one 9 Bdataidx fun g_0 g_1 => .DATA_DROP g_0 g_1,
  .two 10 Bmemidx Bmemidx fun g_0 g_1 g_2 => .MEMORY_COPY g_0 g_1 g_2,
  .one 11 Bmemidx fun g_0 g_1 => .MEMORY_FILL g_0 g_1,
  .alone 0 fun g_0 => .CVTOP_I32_F32_TRUNC_SAT_S g_0,
  .alone 1 fun g_0 => .CVTOP_I32_F32_TRUNC_SAT_U g_0,
  .alone 2 fun g_0 => .CVTOP_I32_F64_TRUNC_SAT_S g_0,
  .alone 3 fun g_0 => .CVTOP_I32_F64_TRUNC_SAT_U g_0,
  .alone 4 fun g_0 => .CVTOP_I64_F32_TRUNC_SAT_S g_0,
  .alone 5 fun g_0 => .CVTOP_I64_F32_TRUNC_SAT_U g_0,
  .alone 6 fun g_0 => .CVTOP_I64_F64_TRUNC_SAT_S g_0,
  .alone 7 fun g_0 => .CVTOP_I64_F64_TRUNC_SAT_U g_0,
  .alone 19 fun g_0 => .WIDEOP_I64_ADD128 (by decide +kernel) g_0,
  .alone 20 fun g_0 => .WIDEOP_I64_SUB128 (by decide +kernel) g_0,
  .alone 21 fun g_0 => .EXTWIDEOP_I64_MUL_WIDE_S (by decide +kernel) g_0,
  .alone 22 fun g_0 => .EXTWIDEOP_I64_MUL_WIDE_U (by decide +kernel) g_0]

/-- spec 016 FR2: none is missing. -/
theorem complete_FC : Numbered.Complete rows_FC := by
  intro bs v g
  cases g with
  | TABLE_INIT g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | ELEM_DROP g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | TABLE_COPY g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | TABLE_GROW g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | TABLE_SIZE g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | TABLE_FILL g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | MEMORY_INIT g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | DATA_DROP g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | MEMORY_COPY g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | MEMORY_FILL g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | CVTOP_I32_F32_TRUNC_SAT_S g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I32_F32_TRUNC_SAT_U g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I32_F64_TRUNC_SAT_S g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I32_F64_TRUNC_SAT_U g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I64_F32_TRUNC_SAT_S g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I64_F32_TRUNC_SAT_U g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I64_F64_TRUNC_SAT_S g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | CVTOP_I64_F64_TRUNC_SAT_U g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | WIDEOP_I64_ADD128 _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | WIDEOP_I64_SUB128 _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | EXTWIDEOP_I64_MUL_WIDE_S _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | EXTWIDEOP_I64_MUL_WIDE_U _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩

/-- The instructions behind 0xFD, by the number that follows it. -/
def rows_FD : List (Numbered 0xFD) := [
  .one 0 Bmemarg fun g_0 g_1 => .VLOAD_V128 g_0 g_1,
  .one 1 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_8_8_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 2 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_8_8_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 3 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_16_4_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 4 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_16_4_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 5 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_32_2_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 6 Bmemarg fun g_0 g_1 => .VLOAD_V128_SHAPE_X_32_2_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 7 Bmemarg fun g_0 g_1 => .VLOAD_V128_SPLAT_8 (by decide +kernel) g_0 g_1,
  .one 8 Bmemarg fun g_0 g_1 => .VLOAD_V128_SPLAT_16 (by decide +kernel) g_0 g_1,
  .one 9 Bmemarg fun g_0 g_1 => .VLOAD_V128_SPLAT_32 (by decide +kernel) g_0 g_1,
  .one 10 Bmemarg fun g_0 g_1 => .VLOAD_V128_SPLAT_64 (by decide +kernel) g_0 g_1,
  .one 11 Bmemarg fun g_0 g_1 => .VSTORE_V128 g_0 g_1,
  .two 84 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VLOAD_LANE_V128_8 (by decide +kernel) g_0 g_1 g_2,
  .two 85 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VLOAD_LANE_V128_16 (by decide +kernel) g_0 g_1 g_2,
  .two 86 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VLOAD_LANE_V128_32 (by decide +kernel) g_0 g_1 g_2,
  .two 87 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VLOAD_LANE_V128_64 (by decide +kernel) g_0 g_1 g_2,
  .two 88 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VSTORE_LANE_V128_8 (by decide +kernel) g_0 g_1 g_2,
  .two 89 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VSTORE_LANE_V128_16 (by decide +kernel) g_0 g_1 g_2,
  .two 90 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VSTORE_LANE_V128_32 (by decide +kernel) g_0 g_1 g_2,
  .two 91 Bmemarg Blaneidx fun g_0 g_1 g_2 => .VSTORE_LANE_V128_64 (by decide +kernel) g_0 g_1 g_2,
  .one 92 Bmemarg fun g_0 g_1 => .VLOAD_V128_ZERO_32 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 93 Bmemarg fun g_0 g_1 => .VLOAD_V128_ZERO_64 (by decide +kernel) (by decide +kernel) g_0 g_1,
  vconst,
  vshuffle,
  .alone 14 fun g_0 => .VSWIZZLOP_X_I8_16_SWIZZLE (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 256 fun g_0 => .VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 15 fun g_0 => .VSPLAT_X_I8_16 (by decide +kernel) (by decide +kernel) g_0,
  .alone 16 fun g_0 => .VSPLAT_X_I16_8 (by decide +kernel) (by decide +kernel) g_0,
  .alone 17 fun g_0 => .VSPLAT_X_I32_4 (by decide +kernel) (by decide +kernel) g_0,
  .alone 18 fun g_0 => .VSPLAT_X_I64_2 (by decide +kernel) (by decide +kernel) g_0,
  .alone 19 fun g_0 => .VSPLAT_X_F32_4 (by decide +kernel) (by decide +kernel) g_0,
  .alone 20 fun g_0 => .VSPLAT_X_F64_2 (by decide +kernel) (by decide +kernel) g_0,
  .one 21 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I8_16_S (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 22 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I8_16_U (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 23 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_I8_16 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .one 24 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I16_8_S (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 25 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I16_8_U (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 26 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_I16_8 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .one 27 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I32_4 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 28 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_I32_4 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .one 29 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_I64_2 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 30 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_I64_2 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .one 31 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_F32_4 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 32 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_F32_4 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .one 33 Blaneidx fun g_0 g_1 => .VEXTRACT_LANE_X_F64_2 (by decide +kernel) (by decide +kernel) (by unfold Instr.VEXTRACT_LANE_ok; decide +kernel) g_0 (lane_is _) g_1,
  .one 34 Blaneidx fun g_0 g_1 => .VREPLACE_LANE_X_F64_2 (by decide +kernel) (by decide +kernel) g_0 (lane_is _) g_1,
  .alone 35 fun g_0 => .VRELOP_X_I8_16_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 36 fun g_0 => .VRELOP_X_I8_16_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 37 fun g_0 => .VRELOP_X_I8_16_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 38 fun g_0 => .VRELOP_X_I8_16_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 39 fun g_0 => .VRELOP_X_I8_16_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 40 fun g_0 => .VRELOP_X_I8_16_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 41 fun g_0 => .VRELOP_X_I8_16_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 42 fun g_0 => .VRELOP_X_I8_16_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 43 fun g_0 => .VRELOP_X_I8_16_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 44 fun g_0 => .VRELOP_X_I8_16_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 45 fun g_0 => .VRELOP_X_I16_8_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 46 fun g_0 => .VRELOP_X_I16_8_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 47 fun g_0 => .VRELOP_X_I16_8_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 48 fun g_0 => .VRELOP_X_I16_8_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 49 fun g_0 => .VRELOP_X_I16_8_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 50 fun g_0 => .VRELOP_X_I16_8_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 51 fun g_0 => .VRELOP_X_I16_8_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 52 fun g_0 => .VRELOP_X_I16_8_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 53 fun g_0 => .VRELOP_X_I16_8_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 54 fun g_0 => .VRELOP_X_I16_8_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 55 fun g_0 => .VRELOP_X_I32_4_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 56 fun g_0 => .VRELOP_X_I32_4_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 57 fun g_0 => .VRELOP_X_I32_4_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 58 fun g_0 => .VRELOP_X_I32_4_LT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 59 fun g_0 => .VRELOP_X_I32_4_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 60 fun g_0 => .VRELOP_X_I32_4_GT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 61 fun g_0 => .VRELOP_X_I32_4_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 62 fun g_0 => .VRELOP_X_I32_4_LE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 63 fun g_0 => .VRELOP_X_I32_4_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 64 fun g_0 => .VRELOP_X_I32_4_GE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 65 fun g_0 => .VRELOP_X_F32_4_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 66 fun g_0 => .VRELOP_X_F32_4_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 67 fun g_0 => .VRELOP_X_F32_4_LT (by decide +kernel) (by decide +kernel) g_0,
  .alone 68 fun g_0 => .VRELOP_X_F32_4_GT (by decide +kernel) (by decide +kernel) g_0,
  .alone 69 fun g_0 => .VRELOP_X_F32_4_LE (by decide +kernel) (by decide +kernel) g_0,
  .alone 70 fun g_0 => .VRELOP_X_F32_4_GE (by decide +kernel) (by decide +kernel) g_0,
  .alone 71 fun g_0 => .VRELOP_X_F64_2_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 72 fun g_0 => .VRELOP_X_F64_2_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 73 fun g_0 => .VRELOP_X_F64_2_LT (by decide +kernel) (by decide +kernel) g_0,
  .alone 74 fun g_0 => .VRELOP_X_F64_2_GT (by decide +kernel) (by decide +kernel) g_0,
  .alone 75 fun g_0 => .VRELOP_X_F64_2_LE (by decide +kernel) (by decide +kernel) g_0,
  .alone 76 fun g_0 => .VRELOP_X_F64_2_GE (by decide +kernel) (by decide +kernel) g_0,
  .alone 77 fun g_0 => .VVUNOP_V128_NOT g_0,
  .alone 78 fun g_0 => .VVBINOP_V128_AND g_0,
  .alone 79 fun g_0 => .VVBINOP_V128_ANDNOT g_0,
  .alone 80 fun g_0 => .VVBINOP_V128_OR g_0,
  .alone 81 fun g_0 => .VVBINOP_V128_XOR g_0,
  .alone 82 fun g_0 => .VVTERNOP_V128_BITSELECT g_0,
  .alone 83 fun g_0 => .VVTESTOP_V128_ANY_TRUE g_0,
  .alone 96 fun g_0 => .VUNOP_X_I8_16_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 97 fun g_0 => .VUNOP_X_I8_16_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 98 fun g_0 => .VUNOP_X_I8_16_POPCNT (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 99 fun g_0 => .VTESTOP_X_I8_16_ALL_TRUE (by decide +kernel) (by decide +kernel) g_0,
  .alone 100 fun g_0 => .VBITMASK_X_I8_16 (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 101 fun g_0 => .VNARROW_X_I8_16_X_I16_8_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel) g_0,
  .alone 102 fun g_0 => .VNARROW_X_I8_16_X_I16_8_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel) g_0,
  .alone 107 fun g_0 => .VSHIFTOP_X_I8_16_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 108 fun g_0 => .VSHIFTOP_X_I8_16_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 109 fun g_0 => .VSHIFTOP_X_I8_16_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 110 fun g_0 => .VBINOP_X_I8_16_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 111 fun g_0 => .VBINOP_X_I8_16_ADD_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 112 fun g_0 => .VBINOP_X_I8_16_ADD_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 113 fun g_0 => .VBINOP_X_I8_16_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 114 fun g_0 => .VBINOP_X_I8_16_SUB_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 115 fun g_0 => .VBINOP_X_I8_16_SUB_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 118 fun g_0 => .VBINOP_X_I8_16_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 119 fun g_0 => .VBINOP_X_I8_16_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 120 fun g_0 => .VBINOP_X_I8_16_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 121 fun g_0 => .VBINOP_X_I8_16_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 123 fun g_0 => .VBINOP_X_I8_16_AVGR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 124 fun g_0 => .VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 125 fun g_0 => .VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 128 fun g_0 => .VUNOP_X_I16_8_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 129 fun g_0 => .VUNOP_X_I16_8_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 130 fun g_0 => .VBINOP_X_I16_8_Q15MULR_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 142 fun g_0 => .VBINOP_X_I16_8_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 143 fun g_0 => .VBINOP_X_I16_8_ADD_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 144 fun g_0 => .VBINOP_X_I16_8_ADD_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 145 fun g_0 => .VBINOP_X_I16_8_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 146 fun g_0 => .VBINOP_X_I16_8_SUB_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 147 fun g_0 => .VBINOP_X_I16_8_SUB_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 149 fun g_0 => .VBINOP_X_I16_8_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 150 fun g_0 => .VBINOP_X_I16_8_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 151 fun g_0 => .VBINOP_X_I16_8_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 152 fun g_0 => .VBINOP_X_I16_8_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 153 fun g_0 => .VBINOP_X_I16_8_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 155 fun g_0 => .VBINOP_X_I16_8_AVGR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 273 fun g_0 => .VBINOP_X_I16_8_RELAXED_Q15MULR_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 131 fun g_0 => .VTESTOP_X_I16_8_ALL_TRUE (by decide +kernel) (by decide +kernel) g_0,
  .alone 132 fun g_0 => .VBITMASK_X_I16_8 (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 133 fun g_0 => .VNARROW_X_I16_8_X_I32_4_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel) g_0,
  .alone 134 fun g_0 => .VNARROW_X_I16_8_X_I32_4_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by unfold Instr.VNARROW_ok; decide +kernel) g_0,
  .alone 135 fun g_0 => .VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 136 fun g_0 => .VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 137 fun g_0 => .VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 138 fun g_0 => .VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 139 fun g_0 => .VSHIFTOP_X_I16_8_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 140 fun g_0 => .VSHIFTOP_X_I16_8_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 141 fun g_0 => .VSHIFTOP_X_I16_8_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 156 fun g_0 => .VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 157 fun g_0 => .VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 158 fun g_0 => .VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 159 fun g_0 => .VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 274 fun g_0 => .VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 126 fun g_0 => .VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 127 fun g_0 => .VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 160 fun g_0 => .VUNOP_X_I32_4_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 161 fun g_0 => .VUNOP_X_I32_4_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 163 fun g_0 => .VTESTOP_X_I32_4_ALL_TRUE (by decide +kernel) (by decide +kernel) g_0,
  .alone 164 fun g_0 => .VBITMASK_X_I32_4 (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 167 fun g_0 => .VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 168 fun g_0 => .VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 169 fun g_0 => .VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 170 fun g_0 => .VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 171 fun g_0 => .VSHIFTOP_X_I32_4_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 172 fun g_0 => .VSHIFTOP_X_I32_4_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 173 fun g_0 => .VSHIFTOP_X_I32_4_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 174 fun g_0 => .VBINOP_X_I32_4_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 177 fun g_0 => .VBINOP_X_I32_4_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 181 fun g_0 => .VBINOP_X_I32_4_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 182 fun g_0 => .VBINOP_X_I32_4_MIN_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 183 fun g_0 => .VBINOP_X_I32_4_MIN_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 184 fun g_0 => .VBINOP_X_I32_4_MAX_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 185 fun g_0 => .VBINOP_X_I32_4_MAX_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 186 fun g_0 => .VEXTBINOP_X_I32_4_X_I16_8_DOT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 188 fun g_0 => .VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 189 fun g_0 => .VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 190 fun g_0 => .VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 191 fun g_0 => .VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 275 fun g_0 => .VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 192 fun g_0 => .VUNOP_X_I64_2_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 193 fun g_0 => .VUNOP_X_I64_2_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 195 fun g_0 => .VTESTOP_X_I64_2_ALL_TRUE (by decide +kernel) (by decide +kernel) g_0,
  .alone 196 fun g_0 => .VBITMASK_X_I64_2 (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 199 fun g_0 => .VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 200 fun g_0 => .VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 201 fun g_0 => .VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 202 fun g_0 => .VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 203 fun g_0 => .VSHIFTOP_X_I64_2_SHL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 204 fun g_0 => .VSHIFTOP_X_I64_2_SHR_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 205 fun g_0 => .VSHIFTOP_X_I64_2_SHR_U (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 206 fun g_0 => .VBINOP_X_I64_2_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 209 fun g_0 => .VBINOP_X_I64_2_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 213 fun g_0 => .VBINOP_X_I64_2_MUL (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 214 fun g_0 => .VRELOP_X_I64_2_EQ (by decide +kernel) (by decide +kernel) g_0,
  .alone 215 fun g_0 => .VRELOP_X_I64_2_NE (by decide +kernel) (by decide +kernel) g_0,
  .alone 216 fun g_0 => .VRELOP_X_I64_2_LT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 217 fun g_0 => .VRELOP_X_I64_2_GT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 218 fun g_0 => .VRELOP_X_I64_2_LE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 219 fun g_0 => .VRELOP_X_I64_2_GE_S (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 220 fun g_0 => .VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 221 fun g_0 => .VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 222 fun g_0 => .VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 223 fun g_0 => .VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 103 fun g_0 => .VUNOP_X_F32_4_CEIL (by decide +kernel) (by decide +kernel) g_0,
  .alone 104 fun g_0 => .VUNOP_X_F32_4_FLOOR (by decide +kernel) (by decide +kernel) g_0,
  .alone 105 fun g_0 => .VUNOP_X_F32_4_TRUNC (by decide +kernel) (by decide +kernel) g_0,
  .alone 106 fun g_0 => .VUNOP_X_F32_4_NEAREST (by decide +kernel) (by decide +kernel) g_0,
  .alone 224 fun g_0 => .VUNOP_X_F32_4_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 225 fun g_0 => .VUNOP_X_F32_4_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 227 fun g_0 => .VUNOP_X_F32_4_SQRT (by decide +kernel) (by decide +kernel) g_0,
  .alone 228 fun g_0 => .VBINOP_X_F32_4_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 229 fun g_0 => .VBINOP_X_F32_4_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 230 fun g_0 => .VBINOP_X_F32_4_MUL (by decide +kernel) (by decide +kernel) g_0,
  .alone 231 fun g_0 => .VBINOP_X_F32_4_DIV (by decide +kernel) (by decide +kernel) g_0,
  .alone 232 fun g_0 => .VBINOP_X_F32_4_MIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 233 fun g_0 => .VBINOP_X_F32_4_MAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 234 fun g_0 => .VBINOP_X_F32_4_PMIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 235 fun g_0 => .VBINOP_X_F32_4_PMAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 269 fun g_0 => .VBINOP_X_F32_4_RELAXED_MIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 270 fun g_0 => .VBINOP_X_F32_4_RELAXED_MAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 261 fun g_0 => .VTERNOP_X_F32_4_RELAXED_MADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 262 fun g_0 => .VTERNOP_X_F32_4_RELAXED_NMADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 116 fun g_0 => .VUNOP_X_F64_2_CEIL (by decide +kernel) (by decide +kernel) g_0,
  .alone 117 fun g_0 => .VUNOP_X_F64_2_FLOOR (by decide +kernel) (by decide +kernel) g_0,
  .alone 122 fun g_0 => .VUNOP_X_F64_2_TRUNC (by decide +kernel) (by decide +kernel) g_0,
  .alone 148 fun g_0 => .VUNOP_X_F64_2_NEAREST (by decide +kernel) (by decide +kernel) g_0,
  .alone 236 fun g_0 => .VUNOP_X_F64_2_ABS (by decide +kernel) (by decide +kernel) g_0,
  .alone 237 fun g_0 => .VUNOP_X_F64_2_NEG (by decide +kernel) (by decide +kernel) g_0,
  .alone 239 fun g_0 => .VUNOP_X_F64_2_SQRT (by decide +kernel) (by decide +kernel) g_0,
  .alone 240 fun g_0 => .VBINOP_X_F64_2_ADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 241 fun g_0 => .VBINOP_X_F64_2_SUB (by decide +kernel) (by decide +kernel) g_0,
  .alone 242 fun g_0 => .VBINOP_X_F64_2_MUL (by decide +kernel) (by decide +kernel) g_0,
  .alone 243 fun g_0 => .VBINOP_X_F64_2_DIV (by decide +kernel) (by decide +kernel) g_0,
  .alone 244 fun g_0 => .VBINOP_X_F64_2_MIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 245 fun g_0 => .VBINOP_X_F64_2_MAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 246 fun g_0 => .VBINOP_X_F64_2_PMIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 247 fun g_0 => .VBINOP_X_F64_2_PMAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 271 fun g_0 => .VBINOP_X_F64_2_RELAXED_MIN (by decide +kernel) (by decide +kernel) g_0,
  .alone 272 fun g_0 => .VBINOP_X_F64_2_RELAXED_MAX (by decide +kernel) (by decide +kernel) g_0,
  .alone 263 fun g_0 => .VTERNOP_X_F64_2_RELAXED_MADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 264 fun g_0 => .VTERNOP_X_F64_2_RELAXED_NMADD (by decide +kernel) (by decide +kernel) g_0,
  .alone 265 fun g_0 => .VTERNOP_X_I8_16_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel) g_0,
  .alone 266 fun g_0 => .VTERNOP_X_I16_8_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel) g_0,
  .alone 267 fun g_0 => .VTERNOP_X_I32_4_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel) g_0,
  .alone 268 fun g_0 => .VTERNOP_X_I64_2_RELAXED_LANESELECT (by decide +kernel) (by decide +kernel) g_0,
  .alone 94 fun g_0 => .VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 95 fun g_0 => .VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 248 fun g_0 => .VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 249 fun g_0 => .VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 250 fun g_0 => .VCVTOP_X_F32_4_X_I32_4_CONVERT_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 251 fun g_0 => .VCVTOP_X_F32_4_X_I32_4_CONVERT_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 252 fun g_0 => .VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 253 fun g_0 => .VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 254 fun g_0 => .VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 255 fun g_0 => .VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 257 fun g_0 => .VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 258 fun g_0 => .VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 259 fun g_0 => .VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0,
  .alone 260 fun g_0 => .VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) g_0]

/-- spec 016 FR2: none is missing. -/
theorem complete_FD : Numbered.Complete rows_FD := by
  intro bs v g
  cases g with
  | VLOAD_V128 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_8_8_S _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_8_8_U _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_16_4_S _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_16_4_U _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_32_2_S _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SHAPE_X_32_2_U _ _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SPLAT_8 _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SPLAT_16 _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SPLAT_32 _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_SPLAT_64 _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VSTORE_V128 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_LANE_V128_8 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VLOAD_LANE_V128_16 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VLOAD_LANE_V128_32 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VLOAD_LANE_V128_64 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VSTORE_LANE_V128_8 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VSTORE_LANE_V128_16 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VSTORE_LANE_V128_32 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VSTORE_LANE_V128_64 _ g_0 g_1 g_2 => exact Numbered.Complete.intro (List.append_assoc ..) g_0 rfl ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩
  | VLOAD_V128_ZERO_32 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VLOAD_V128_ZERO_64 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VCONST_V128 g_0 g_1 g_2 g_3 g_4 => exact vconst_complete rfl g_0 g_1 g_2 g_3 g_4
  | VSHUFFLE_X_I8_16 _ _ _ _ g_0 g_1 g_2 g_3 g_4 g_5 g_6 => exact vshuffle_complete rfl g_0 g_1 g_2 g_3 g_4 g_5 g_6
  | VSWIZZLOP_X_I8_16_SWIZZLE _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_I8_16 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_I16_8 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_I32_4 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_I64_2 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_F32_4 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSPLAT_X_F64_2 _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTRACT_LANE_X_I8_16_S _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_I8_16_U _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_I8_16 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_I16_8_S _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_I16_8_U _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_I16_8 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_I32_4 _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_I32_4 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_I64_2 _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_I64_2 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_F32_4 _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_F32_4 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VEXTRACT_LANE_X_F64_2 _ _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VREPLACE_LANE_X_F64_2 _ _ g_0 _ g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | VRELOP_X_I8_16_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_LT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_LT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_GT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_GT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_LE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_LE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_GE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I8_16_GE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_LT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_LT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_GT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_GT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_LE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_LE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_GE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I16_8_GE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_LT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_LT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_GT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_GT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_LE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_LE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_GE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I32_4_GE_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_LT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_GT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_LE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F32_4_GE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_LT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_GT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_LE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_F64_2_GE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVUNOP_V128_NOT g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVBINOP_V128_AND g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVBINOP_V128_ANDNOT g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVBINOP_V128_OR g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVBINOP_V128_XOR g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVTERNOP_V128_BITSELECT g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VVTESTOP_V128_ANY_TRUE g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I8_16_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I8_16_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I8_16_POPCNT _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTESTOP_X_I8_16_ALL_TRUE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBITMASK_X_I8_16 _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VNARROW_X_I8_16_X_I16_8_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VNARROW_X_I8_16_X_I16_8_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I8_16_SHL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I8_16_SHR_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I8_16_SHR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_ADD_SAT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_ADD_SAT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_SUB_SAT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_SUB_SAT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_MIN_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_MIN_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_MAX_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_MAX_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I8_16_AVGR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I16_8_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I16_8_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_Q15MULR_SAT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_ADD_SAT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_ADD_SAT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_SUB_SAT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_SUB_SAT_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_MUL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_MIN_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_MIN_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_MAX_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_MAX_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_AVGR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I16_8_RELAXED_Q15MULR_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTESTOP_X_I16_8_ALL_TRUE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBITMASK_X_I16_8 _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VNARROW_X_I16_8_X_I32_4_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VNARROW_X_I16_8_X_I32_4_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I16_8_SHL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I16_8_SHR_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I16_8_SHR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I32_4_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I32_4_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTESTOP_X_I32_4_ALL_TRUE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBITMASK_X_I32_4 _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I32_4_SHL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I32_4_SHR_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I32_4_SHR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_MUL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_MIN_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_MIN_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_MAX_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I32_4_MAX_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I32_4_X_I16_8_DOT_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I64_2_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_I64_2_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTESTOP_X_I64_2_ALL_TRUE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBITMASK_X_I64_2 _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I64_2_SHL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I64_2_SHR_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VSHIFTOP_X_I64_2_SHR_U _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I64_2_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I64_2_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_I64_2_MUL _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_EQ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_NE _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_LT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_GT_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_LE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VRELOP_X_I64_2_GE_S _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U _ _ _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_CEIL _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_FLOOR _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_TRUNC _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_NEAREST _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F32_4_SQRT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_MUL _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_DIV _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_MIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_MAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_PMIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_PMAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_RELAXED_MIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F32_4_RELAXED_MAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_F32_4_RELAXED_MADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_F32_4_RELAXED_NMADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_CEIL _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_FLOOR _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_TRUNC _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_NEAREST _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_ABS _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_NEG _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VUNOP_X_F64_2_SQRT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_ADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_SUB _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_MUL _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_DIV _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_MIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_MAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_PMIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_PMAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_RELAXED_MIN _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VBINOP_X_F64_2_RELAXED_MAX _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_F64_2_RELAXED_MADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_F64_2_RELAXED_NMADD _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_I8_16_RELAXED_LANESELECT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_I16_8_RELAXED_LANESELECT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_I32_4_RELAXED_LANESELECT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VTERNOP_X_I64_2_RELAXED_LANESELECT _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_S _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_U _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO _ _ _ _ _ g_0 => exact Numbered.Complete.intro (List.append_nil _).symm g_0 rfl ⟨rfl, rfl⟩

/-- The instructions behind 0xFE, by the number that follows it. -/
def rows_FE : List (Numbered 0xFE) := [
  .one 0 Bmemarg fun g_0 g_1 => .MEMORY_NOTIFY g_0 g_1,
  .one 1 Bmemarg fun g_0 g_1 => .MEMORY_WAIT_I32 g_0 g_1,
  .one 2 Bmemarg fun g_0 g_1 => .MEMORY_WAIT_I64 g_0 g_1,
  fence,
  .one 16 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I32 g_0 g_1,
  .one 17 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I64 g_0 g_1,
  .one 18 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I32_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 19 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I32_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 20 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I64_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 21 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I64_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 22 Bmemarg fun g_0 g_1 => .ATOMIC_LOAD_I64_32 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 23 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I32 g_0 g_1,
  .one 24 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I64 g_0 g_1,
  .one 25 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I32_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 26 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I32_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 27 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I64_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 28 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I64_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 29 Bmemarg fun g_0 g_1 => .ATOMIC_STORE_I64_32 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 30 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_ADD g_0 g_1,
  .one 31 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_ADD g_0 g_1,
  .one 32 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_ADD (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 33 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_ADD (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 34 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_ADD (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 35 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_ADD (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 36 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_ADD (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 37 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_SUB g_0 g_1,
  .one 38 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_SUB g_0 g_1,
  .one 39 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_SUB (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 40 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_SUB (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 41 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_SUB (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 42 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_SUB (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 43 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_SUB (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 44 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_AND g_0 g_1,
  .one 45 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_AND g_0 g_1,
  .one 46 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_AND (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 47 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_AND (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 48 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_AND (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 49 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_AND (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 50 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_AND (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 51 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_OR g_0 g_1,
  .one 52 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_OR g_0 g_1,
  .one 53 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_OR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 54 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_OR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 55 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_OR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 56 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_OR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 57 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_OR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 58 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_XOR g_0 g_1,
  .one 59 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_XOR g_0 g_1,
  .one 60 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_XOR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 61 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_XOR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 62 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_XOR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 63 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_XOR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 64 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_XOR (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 65 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_XCHG g_0 g_1,
  .one 66 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_XCHG g_0 g_1,
  .one 67 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_8_XCHG (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 68 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I32_16_XCHG (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 69 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_8_XCHG (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 70 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_16_XCHG (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 71 Bmemarg fun g_0 g_1 => .ATOMIC_RMW_I64_32_XCHG (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 72 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I32 g_0 g_1,
  .one 73 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I64 g_0 g_1,
  .one 74 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I32_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 75 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I32_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 76 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I64_8 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 77 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I64_16 (by decide +kernel) (by decide +kernel) g_0 g_1,
  .one 78 Bmemarg fun g_0 g_1 => .ATOMIC_CMPXCHG_I64_32 (by decide +kernel) (by decide +kernel) g_0 g_1]

/-- spec 016 FR2: none is missing. -/
theorem complete_FE : Numbered.Complete rows_FE := by
  intro bs v g
  cases g with
  | MEMORY_NOTIFY g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | MEMORY_WAIT_I32 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | MEMORY_WAIT_I64 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_FENCE g_0 => exact fence_complete rfl g_0
  | ATOMIC_LOAD_I32 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I64 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I32_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I32_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I64_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I64_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_LOAD_I64_32 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I32 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I64 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I32_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I32_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I64_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I64_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_STORE_I64_32 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_ADD g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_ADD g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_ADD _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_ADD _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_ADD _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_ADD _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_ADD _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_SUB g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_SUB g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_SUB _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_SUB _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_SUB _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_SUB _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_SUB _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_AND g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_AND g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_AND _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_AND _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_AND _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_AND _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_AND _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_OR g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_OR g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_OR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_OR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_OR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_OR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_OR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_XOR g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_XOR g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_XOR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_XOR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_XOR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_XOR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_XOR _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_XCHG g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_XCHG g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_8_XCHG _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I32_16_XCHG _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_8_XCHG _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_16_XCHG _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_RMW_I64_32_XCHG _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I32 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I64 g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I32_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I32_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I64_8 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I64_16 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩
  | ATOMIC_CMPXCHG_I64_32 _ _ g_0 g_1 => exact Numbered.Complete.intro rfl g_0 rfl ⟨_, g_1, rfl⟩

/-- The bytes that a block begins with. -/
def isBlock (b : Byte) : Bool := b == 0x02 || b == 0x03 || b == 0x04 || b == 0x06 || b == 0x1F

/-- The other instructions, by their first byte. -/
def opcodes : List Opcode := [
  .byte 0x00 _ (.UNREACHABLE),
  .byte 0x01 _ (.NOP),
  .byte 0x1A _ (.DROP),
  .byte 0x1B _ (.SELECT),
  .one 0x1C (Blist Bvaltype) fun g_1 => .SELECT_2 g_1,
  .one 0x08 Btagidx fun g_1 => .THROW g_1,
  .one 0x09 Blabelidx fun g_1 => .RETHROW g_1,
  .byte 0x0A _ (.THROW_REF),
  .one 0x0C Blabelidx fun g_1 => .BR g_1,
  .one 0x0D Blabelidx fun g_1 => .BR_IF g_1,
  .two 0x0E (Blist Blabelidx) Blabelidx fun g_1 g_2 => .BR_TABLE g_1 g_2,
  .byte 0x0F _ (.RETURN),
  .one 0x10 Bfuncidx fun g_1 => .CALL g_1,
  .two 0x11 Btypeidx Btableidx fun g_1 g_2 => .CALL_INDIRECT_IDX g_1 g_2,
  .one 0x12 Bfuncidx fun g_1 => .RETURN_CALL g_1,
  .two 0x13 Btypeidx Btableidx fun g_1 g_2 => .RETURN_CALL_INDIRECT_IDX g_1 g_2,
  .one 0x14 Btypeidx fun g_1 => .CALL_REF_IDX g_1,
  .one 0x15 Btypeidx fun g_1 => .RETURN_CALL_REF_IDX g_1,
  .one 0xD5 Blabelidx fun g_1 => .BR_ON_NULL g_1,
  .one 0xD6 Blabelidx fun g_1 => .BR_ON_NON_NULL g_1,
  .one 0x20 Blocalidx fun g_1 => .LOCAL_GET g_1,
  .one 0x21 Blocalidx fun g_1 => .LOCAL_SET g_1,
  .one 0x22 Blocalidx fun g_1 => .LOCAL_TEE g_1,
  .one 0x23 Bglobalidx fun g_1 => .GLOBAL_GET g_1,
  .one 0x24 Bglobalidx fun g_1 => .GLOBAL_SET g_1,
  .one 0x25 Btableidx fun g_1 => .TABLE_GET g_1,
  .one 0x26 Btableidx fun g_1 => .TABLE_SET g_1,
  .one 0x28 Bmemarg fun g_1 => .LOAD_I32 g_1,
  .one 0x29 Bmemarg fun g_1 => .LOAD_I64 g_1,
  .one 0x2A Bmemarg fun g_1 => .LOAD_F32 g_1,
  .one 0x2B Bmemarg fun g_1 => .LOAD_F64 g_1,
  .one 0x2C Bmemarg fun g_1 => .LOAD_I32_8_S (by decide +kernel) (by decide +kernel) g_1,
  .one 0x2D Bmemarg fun g_1 => .LOAD_I32_8_U (by decide +kernel) (by decide +kernel) g_1,
  .one 0x2E Bmemarg fun g_1 => .LOAD_I32_16_S (by decide +kernel) (by decide +kernel) g_1,
  .one 0x2F Bmemarg fun g_1 => .LOAD_I32_16_U (by decide +kernel) (by decide +kernel) g_1,
  .one 0x30 Bmemarg fun g_1 => .LOAD_I64_8_S (by decide +kernel) (by decide +kernel) g_1,
  .one 0x31 Bmemarg fun g_1 => .LOAD_I64_8_U (by decide +kernel) (by decide +kernel) g_1,
  .one 0x32 Bmemarg fun g_1 => .LOAD_I64_16_S (by decide +kernel) (by decide +kernel) g_1,
  .one 0x33 Bmemarg fun g_1 => .LOAD_I64_16_U (by decide +kernel) (by decide +kernel) g_1,
  .one 0x34 Bmemarg fun g_1 => .LOAD_I64_32_S (by decide +kernel) (by decide +kernel) g_1,
  .one 0x35 Bmemarg fun g_1 => .LOAD_I64_32_U (by decide +kernel) (by decide +kernel) g_1,
  .one 0x36 Bmemarg fun g_1 => .STORE_I32 g_1,
  .one 0x37 Bmemarg fun g_1 => .STORE_I64 g_1,
  .one 0x38 Bmemarg fun g_1 => .STORE_F32 g_1,
  .one 0x39 Bmemarg fun g_1 => .STORE_F64 g_1,
  .one 0x3A Bmemarg fun g_1 => .STORE_I32_8 (by decide +kernel) (by decide +kernel) g_1,
  .one 0x3B Bmemarg fun g_1 => .STORE_I32_16 (by decide +kernel) (by decide +kernel) g_1,
  .one 0x3C Bmemarg fun g_1 => .STORE_I64_8 (by decide +kernel) (by decide +kernel) g_1,
  .one 0x3D Bmemarg fun g_1 => .STORE_I64_16 (by decide +kernel) (by decide +kernel) g_1,
  .one 0x3E Bmemarg fun g_1 => .STORE_I64_32 (by decide +kernel) (by decide +kernel) g_1,
  .one 0x3F Bmemidx fun g_1 => .MEMORY_SIZE g_1,
  .one 0x40 Bmemidx fun g_1 => .MEMORY_GROW g_1,
  .one 0xD0 Bheaptype fun g_1 => .REF_NULL g_1,
  .byte 0xD1 _ (.REF_IS_NULL),
  .one 0xD2 Bfuncidx fun g_1 => .REF_FUNC g_1,
  .byte 0xD3 _ (.REF_EQ),
  .byte 0xD4 _ (.REF_AS_NON_NULL),
  .one 0x41 Bi32 fun g_1 => .CONST_I32 g_1,
  .one 0x42 Bi64 fun g_1 => .CONST_I64 g_1,
  .one 0x43 Bf32 fun g_1 => .CONST_F32 g_1,
  .one 0x44 Bf64 fun g_1 => .CONST_F64 g_1,
  .byte 0x45 _ (.TESTOP_I32_EQZ),
  .byte 0x46 _ (.RELOP_I32_EQ),
  .byte 0x47 _ (.RELOP_I32_NE),
  .byte 0x48 _ (.RELOP_I32_LT_S),
  .byte 0x49 _ (.RELOP_I32_LT_U),
  .byte 0x4A _ (.RELOP_I32_GT_S),
  .byte 0x4B _ (.RELOP_I32_GT_U),
  .byte 0x4C _ (.RELOP_I32_LE_S),
  .byte 0x4D _ (.RELOP_I32_LE_U),
  .byte 0x4E _ (.RELOP_I32_GE_S),
  .byte 0x4F _ (.RELOP_I32_GE_U),
  .byte 0x50 _ (.TESTOP_I64_EQZ),
  .byte 0x51 _ (.RELOP_I64_EQ),
  .byte 0x52 _ (.RELOP_I64_NE),
  .byte 0x53 _ (.RELOP_I64_LT_S),
  .byte 0x54 _ (.RELOP_I64_LT_U),
  .byte 0x55 _ (.RELOP_I64_GT_S),
  .byte 0x56 _ (.RELOP_I64_GT_U),
  .byte 0x57 _ (.RELOP_I64_LE_S),
  .byte 0x58 _ (.RELOP_I64_LE_U),
  .byte 0x59 _ (.RELOP_I64_GE_S),
  .byte 0x5A _ (.RELOP_I64_GE_U),
  .byte 0x5B _ (.RELOP_F32_EQ),
  .byte 0x5C _ (.RELOP_F32_NE),
  .byte 0x5D _ (.RELOP_F32_LT),
  .byte 0x5E _ (.RELOP_F32_GT),
  .byte 0x5F _ (.RELOP_F32_LE),
  .byte 0x60 _ (.RELOP_F32_GE),
  .byte 0x61 _ (.RELOP_F64_EQ),
  .byte 0x62 _ (.RELOP_F64_NE),
  .byte 0x63 _ (.RELOP_F64_LT),
  .byte 0x64 _ (.RELOP_F64_GT),
  .byte 0x65 _ (.RELOP_F64_LE),
  .byte 0x66 _ (.RELOP_F64_GE),
  .byte 0x67 _ (.UNOP_I32_CLZ),
  .byte 0x68 _ (.UNOP_I32_CTZ),
  .byte 0x69 _ (.UNOP_I32_POPCNT),
  .byte 0x6A _ (.BINOP_I32_ADD),
  .byte 0x6B _ (.BINOP_I32_SUB),
  .byte 0x6C _ (.BINOP_I32_MUL),
  .byte 0x6D _ (.BINOP_I32_DIV_S),
  .byte 0x6E _ (.BINOP_I32_DIV_U),
  .byte 0x6F _ (.BINOP_I32_REM_S),
  .byte 0x70 _ (.BINOP_I32_REM_U),
  .byte 0x71 _ (.BINOP_I32_AND),
  .byte 0x72 _ (.BINOP_I32_OR),
  .byte 0x73 _ (.BINOP_I32_XOR),
  .byte 0x74 _ (.BINOP_I32_SHL),
  .byte 0x75 _ (.BINOP_I32_SHR_S),
  .byte 0x76 _ (.BINOP_I32_SHR_U),
  .byte 0x77 _ (.BINOP_I32_ROTL),
  .byte 0x78 _ (.BINOP_I32_ROTR),
  .byte 0x79 _ (.UNOP_I64_CLZ),
  .byte 0x7A _ (.UNOP_I64_CTZ),
  .byte 0x7B _ (.UNOP_I64_POPCNT),
  .byte 0xC0 _ (.UNOP_I32_EXTEND_8 (by decide +kernel) (by decide +kernel)),
  .byte 0xC1 _ (.UNOP_I32_EXTEND_16 (by decide +kernel) (by decide +kernel)),
  .byte 0xC2 _ (.UNOP_I64_EXTEND_8 (by decide +kernel) (by decide +kernel)),
  .byte 0xC3 _ (.UNOP_I64_EXTEND_16 (by decide +kernel) (by decide +kernel)),
  .byte 0xC4 _ (.UNOP_I64_EXTEND_32 (by decide +kernel) (by decide +kernel)),
  .byte 0x7C _ (.BINOP_I64_ADD),
  .byte 0x7D _ (.BINOP_I64_SUB),
  .byte 0x7E _ (.BINOP_I64_MUL),
  .byte 0x7F _ (.BINOP_I64_DIV_S),
  .byte 0x80 _ (.BINOP_I64_DIV_U),
  .byte 0x81 _ (.BINOP_I64_REM_S),
  .byte 0x82 _ (.BINOP_I64_REM_U),
  .byte 0x83 _ (.BINOP_I64_AND),
  .byte 0x84 _ (.BINOP_I64_OR),
  .byte 0x85 _ (.BINOP_I64_XOR),
  .byte 0x86 _ (.BINOP_I64_SHL),
  .byte 0x87 _ (.BINOP_I64_SHR_S),
  .byte 0x88 _ (.BINOP_I64_SHR_U),
  .byte 0x89 _ (.BINOP_I64_ROTL),
  .byte 0x8A _ (.BINOP_I64_ROTR),
  .byte 0x8B _ (.UNOP_F32_ABS),
  .byte 0x8C _ (.UNOP_F32_NEG),
  .byte 0x8D _ (.UNOP_F32_CEIL),
  .byte 0x8E _ (.UNOP_F32_FLOOR),
  .byte 0x8F _ (.UNOP_F32_TRUNC),
  .byte 0x90 _ (.UNOP_F32_NEAREST),
  .byte 0x91 _ (.UNOP_F32_SQRT),
  .byte 0x92 _ (.BINOP_F32_ADD),
  .byte 0x93 _ (.BINOP_F32_SUB),
  .byte 0x94 _ (.BINOP_F32_MUL),
  .byte 0x95 _ (.BINOP_F32_DIV),
  .byte 0x96 _ (.BINOP_F32_MIN),
  .byte 0x97 _ (.BINOP_F32_MAX),
  .byte 0x98 _ (.BINOP_F32_COPYSIGN),
  .byte 0x99 _ (.UNOP_F64_ABS),
  .byte 0x9A _ (.UNOP_F64_NEG),
  .byte 0x9B _ (.UNOP_F64_CEIL),
  .byte 0x9C _ (.UNOP_F64_FLOOR),
  .byte 0x9D _ (.UNOP_F64_TRUNC),
  .byte 0x9E _ (.UNOP_F64_NEAREST),
  .byte 0x9F _ (.UNOP_F64_SQRT),
  .byte 0xA0 _ (.BINOP_F64_ADD),
  .byte 0xA1 _ (.BINOP_F64_SUB),
  .byte 0xA2 _ (.BINOP_F64_MUL),
  .byte 0xA3 _ (.BINOP_F64_DIV),
  .byte 0xA4 _ (.BINOP_F64_MIN),
  .byte 0xA5 _ (.BINOP_F64_MAX),
  .byte 0xA6 _ (.BINOP_F64_COPYSIGN),
  .byte 0xA7 _ (.CVTOP_I32_I64_WRAP (by decide +kernel)),
  .byte 0xA8 _ (.CVTOP_I32_F32_TRUNC_S),
  .byte 0xA9 _ (.CVTOP_I32_F32_TRUNC_U),
  .byte 0xAA _ (.CVTOP_I32_F64_TRUNC_S),
  .byte 0xAB _ (.CVTOP_I32_F64_TRUNC_U),
  .byte 0xAC _ (.CVTOP_I64_I32_EXTEND_S (by decide +kernel)),
  .byte 0xAD _ (.CVTOP_I64_I32_EXTEND_U (by decide +kernel)),
  .byte 0xAE _ (.CVTOP_I64_F32_TRUNC_S),
  .byte 0xAF _ (.CVTOP_I64_F32_TRUNC_U),
  .byte 0xB0 _ (.CVTOP_I64_F64_TRUNC_S),
  .byte 0xB1 _ (.CVTOP_I64_F64_TRUNC_U),
  .byte 0xB2 _ (.CVTOP_F32_I32_CONVERT_S),
  .byte 0xB3 _ (.CVTOP_F32_I32_CONVERT_U),
  .byte 0xB4 _ (.CVTOP_F32_I64_CONVERT_S),
  .byte 0xB5 _ (.CVTOP_F32_I64_CONVERT_U),
  .byte 0xB6 _ (.CVTOP_F32_F64_DEMOTE (by decide +kernel)),
  .byte 0xB7 _ (.CVTOP_F64_I32_CONVERT_S),
  .byte 0xB8 _ (.CVTOP_F64_I32_CONVERT_U),
  .byte 0xB9 _ (.CVTOP_F64_I64_CONVERT_S),
  .byte 0xBA _ (.CVTOP_F64_I64_CONVERT_U),
  .byte 0xBB _ (.CVTOP_F64_F32_PROMOTE (by decide +kernel)),
  .byte 0xBC _ (.CVTOP_I32_F32_REINTERPRET (by decide +kernel)),
  .byte 0xBD _ (.CVTOP_I64_F64_REINTERPRET (by decide +kernel)),
  .byte 0xBE _ (.CVTOP_F32_I32_REINTERPRET (by decide +kernel)),
  .byte 0xBF _ (.CVTOP_F64_I64_REINTERPRET (by decide +kernel)),
  .numbered rows_FB complete_FB,
  .numbered rows_FC complete_FC,
  .numbered rows_FD complete_FD,
  .numbered rows_FE complete_FE]

/-- spec 016 FR2: none is missing but for blocks. -/
theorem complete_opcodes {b : Byte} {bs : List Byte} {v : Instr} (g : Spec.Binstr (b :: bs) v) (h : isBlock b = false) :
    ∃ row, opcodes.find? (·.first == b) = some row ∧ row.rest.derives bs v := by
  by_cases h_1 : b = 0xFB
  · subst h_1; exact ⟨_, rfl, g⟩
  by_cases h_2 : b = 0xFC
  · subst h_2; exact ⟨_, rfl, g⟩
  by_cases h_3 : b = 0xFD
  · subst h_3; exact ⟨_, rfl, g⟩
  by_cases h_4 : b = 0xFE
  · subst h_4; exact ⟨_, rfl, g⟩
  cases g with
  | UNREACHABLE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | NOP => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | DROP => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | SELECT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | SELECT_2 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | BLOCK => cases h
  | LOOP => cases h
  | IF_ELSE => cases h
  | IF_ELSE_2 => cases h
  | TRY_CATCH => cases h
  | TRY_CATCH_CATCH_ALL => cases h
  | TRY_DELEGATE => cases h
  | THROW g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | RETHROW g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | THROW_REF => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BR g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | BR_IF g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | BR_TABLE g_1 g_2 => exact ⟨_, rfl, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩
  | RETURN => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CALL g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | CALL_INDIRECT_IDX g_1 g_2 => exact ⟨_, rfl, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩
  | RETURN_CALL g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | RETURN_CALL_INDIRECT_IDX g_1 g_2 => exact ⟨_, rfl, ⟨_, _, _, _, rfl, g_1, g_2, rfl⟩⟩
  | CALL_REF_IDX g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | RETURN_CALL_REF_IDX g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | TRY_TABLE => cases h
  | BR_ON_NULL g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | BR_ON_NON_NULL g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | BR_ON_CAST_REF_REF => exact absurd rfl h_1
  | BR_ON_CAST_FAIL_REF_REF => exact absurd rfl h_1
  | LOCAL_GET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOCAL_SET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOCAL_TEE g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | GLOBAL_GET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | GLOBAL_SET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | TABLE_GET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | TABLE_SET g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | TABLE_INIT => exact absurd rfl h_2
  | ELEM_DROP => exact absurd rfl h_2
  | TABLE_COPY => exact absurd rfl h_2
  | TABLE_GROW => exact absurd rfl h_2
  | TABLE_SIZE => exact absurd rfl h_2
  | TABLE_FILL => exact absurd rfl h_2
  | LOAD_I32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_F32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_F64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I32_8_S _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I32_8_U _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I32_16_S _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I32_16_U _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_8_S _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_8_U _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_16_S _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_16_U _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_32_S _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | LOAD_I64_32_U _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_F32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_F64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I32_8 _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I32_16 _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I64_8 _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I64_16 _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | STORE_I64_32 _ _ g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | MEMORY_SIZE g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | MEMORY_GROW g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | MEMORY_INIT => exact absurd rfl h_2
  | DATA_DROP => exact absurd rfl h_2
  | MEMORY_COPY => exact absurd rfl h_2
  | MEMORY_FILL => exact absurd rfl h_2
  | MEMORY_NOTIFY => exact absurd rfl h_4
  | MEMORY_WAIT_I32 => exact absurd rfl h_4
  | MEMORY_WAIT_I64 => exact absurd rfl h_4
  | ATOMIC_FENCE => exact absurd rfl h_4
  | ATOMIC_LOAD_I32 => exact absurd rfl h_4
  | ATOMIC_LOAD_I64 => exact absurd rfl h_4
  | ATOMIC_LOAD_I32_8 => exact absurd rfl h_4
  | ATOMIC_LOAD_I32_16 => exact absurd rfl h_4
  | ATOMIC_LOAD_I64_8 => exact absurd rfl h_4
  | ATOMIC_LOAD_I64_16 => exact absurd rfl h_4
  | ATOMIC_LOAD_I64_32 => exact absurd rfl h_4
  | ATOMIC_STORE_I32 => exact absurd rfl h_4
  | ATOMIC_STORE_I64 => exact absurd rfl h_4
  | ATOMIC_STORE_I32_8 => exact absurd rfl h_4
  | ATOMIC_STORE_I32_16 => exact absurd rfl h_4
  | ATOMIC_STORE_I64_8 => exact absurd rfl h_4
  | ATOMIC_STORE_I64_16 => exact absurd rfl h_4
  | ATOMIC_STORE_I64_32 => exact absurd rfl h_4
  | ATOMIC_RMW_I32_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I64_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_ADD => exact absurd rfl h_4
  | ATOMIC_RMW_I32_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I64_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_SUB => exact absurd rfl h_4
  | ATOMIC_RMW_I32_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I64_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_AND => exact absurd rfl h_4
  | ATOMIC_RMW_I32_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_OR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_XOR => exact absurd rfl h_4
  | ATOMIC_RMW_I32_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I64_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I32_8_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I32_16_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I64_8_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I64_16_XCHG => exact absurd rfl h_4
  | ATOMIC_RMW_I64_32_XCHG => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I32 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I64 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I32_8 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I32_16 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I64_8 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I64_16 => exact absurd rfl h_4
  | ATOMIC_CMPXCHG_I64_32 => exact absurd rfl h_4
  | REF_NULL g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | REF_IS_NULL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | REF_FUNC g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | REF_EQ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | REF_AS_NON_NULL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | REF_TEST_REF => exact absurd rfl h_1
  | REF_TEST_REF_NULL => exact absurd rfl h_1
  | REF_CAST_REF => exact absurd rfl h_1
  | REF_CAST_REF_NULL => exact absurd rfl h_1
  | STRUCT_NEW => exact absurd rfl h_1
  | STRUCT_NEW_DEFAULT => exact absurd rfl h_1
  | STRUCT_GET => exact absurd rfl h_1
  | STRUCT_GET_S => exact absurd rfl h_1
  | STRUCT_GET_U => exact absurd rfl h_1
  | STRUCT_SET => exact absurd rfl h_1
  | ARRAY_NEW => exact absurd rfl h_1
  | ARRAY_NEW_DEFAULT => exact absurd rfl h_1
  | ARRAY_NEW_FIXED => exact absurd rfl h_1
  | ARRAY_NEW_DATA => exact absurd rfl h_1
  | ARRAY_NEW_ELEM => exact absurd rfl h_1
  | ARRAY_GET => exact absurd rfl h_1
  | ARRAY_GET_S => exact absurd rfl h_1
  | ARRAY_GET_U => exact absurd rfl h_1
  | ARRAY_SET => exact absurd rfl h_1
  | ARRAY_LEN => exact absurd rfl h_1
  | ARRAY_FILL => exact absurd rfl h_1
  | ARRAY_COPY => exact absurd rfl h_1
  | ARRAY_INIT_DATA => exact absurd rfl h_1
  | ARRAY_INIT_ELEM => exact absurd rfl h_1
  | ANY_CONVERT_EXTERN => exact absurd rfl h_1
  | EXTERN_CONVERT_ANY => exact absurd rfl h_1
  | REF_I31 => exact absurd rfl h_1
  | I31_GET_S => exact absurd rfl h_1
  | I31_GET_U => exact absurd rfl h_1
  | CONST_I32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | CONST_I64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | CONST_F32 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | CONST_F64 g_1 => exact ⟨_, rfl, ⟨_, g_1, rfl⟩⟩
  | TESTOP_I32_EQZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_EQ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_NE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_LT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_LT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_GT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_GT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_LE_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_LE_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_GE_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I32_GE_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | TESTOP_I64_EQZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_EQ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_NE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_LT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_LT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_GT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_GT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_LE_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_LE_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_GE_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_I64_GE_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_EQ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_NE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_LT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_GT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_LE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F32_GE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_EQ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_NE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_LT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_GT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_LE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | RELOP_F64_GE => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I32_CLZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I32_CTZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I32_POPCNT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_ADD => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_SUB => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_MUL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_DIV_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_DIV_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_REM_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_REM_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_AND => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_OR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_XOR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_SHL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_SHR_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_SHR_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_ROTL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I32_ROTR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_CLZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_CTZ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_POPCNT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I32_EXTEND_8 _ _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I32_EXTEND_16 _ _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_EXTEND_8 _ _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_EXTEND_16 _ _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_I64_EXTEND_32 _ _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_ADD => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_SUB => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_MUL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_DIV_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_DIV_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_REM_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_REM_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_AND => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_OR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_XOR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_SHL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_SHR_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_SHR_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_ROTL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_I64_ROTR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_ABS => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_NEG => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_CEIL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_FLOOR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_TRUNC => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_NEAREST => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F32_SQRT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_ADD => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_SUB => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_MUL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_DIV => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_MIN => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_MAX => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F32_COPYSIGN => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_ABS => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_NEG => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_CEIL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_FLOOR => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_TRUNC => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_NEAREST => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | UNOP_F64_SQRT => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_ADD => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_SUB => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_MUL => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_DIV => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_MIN => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_MAX => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | BINOP_F64_COPYSIGN => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_I64_WRAP _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F32_TRUNC_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F32_TRUNC_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F64_TRUNC_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F64_TRUNC_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_I32_EXTEND_S _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_I32_EXTEND_U _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_F32_TRUNC_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_F32_TRUNC_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_F64_TRUNC_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_F64_TRUNC_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_I32_CONVERT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_I32_CONVERT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_I64_CONVERT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_I64_CONVERT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_F64_DEMOTE _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_I32_CONVERT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_I32_CONVERT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_I64_CONVERT_S => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_I64_CONVERT_U => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_F32_PROMOTE _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F32_REINTERPRET _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I64_F64_REINTERPRET _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F32_I32_REINTERPRET _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_F64_I64_REINTERPRET _ => exact ⟨_, rfl, ⟨rfl, rfl⟩⟩
  | CVTOP_I32_F32_TRUNC_SAT_S => exact absurd rfl h_2
  | CVTOP_I32_F32_TRUNC_SAT_U => exact absurd rfl h_2
  | CVTOP_I32_F64_TRUNC_SAT_S => exact absurd rfl h_2
  | CVTOP_I32_F64_TRUNC_SAT_U => exact absurd rfl h_2
  | CVTOP_I64_F32_TRUNC_SAT_S => exact absurd rfl h_2
  | CVTOP_I64_F32_TRUNC_SAT_U => exact absurd rfl h_2
  | CVTOP_I64_F64_TRUNC_SAT_S => exact absurd rfl h_2
  | CVTOP_I64_F64_TRUNC_SAT_U => exact absurd rfl h_2
  | WIDEOP_I64_ADD128 => exact absurd rfl h_2
  | WIDEOP_I64_SUB128 => exact absurd rfl h_2
  | EXTWIDEOP_I64_MUL_WIDE_S => exact absurd rfl h_2
  | EXTWIDEOP_I64_MUL_WIDE_U => exact absurd rfl h_2
  | VLOAD_V128 => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_8_8_S => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_8_8_U => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_16_4_S => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_16_4_U => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_32_2_S => exact absurd rfl h_3
  | VLOAD_V128_SHAPE_X_32_2_U => exact absurd rfl h_3
  | VLOAD_V128_SPLAT_8 => exact absurd rfl h_3
  | VLOAD_V128_SPLAT_16 => exact absurd rfl h_3
  | VLOAD_V128_SPLAT_32 => exact absurd rfl h_3
  | VLOAD_V128_SPLAT_64 => exact absurd rfl h_3
  | VSTORE_V128 => exact absurd rfl h_3
  | VLOAD_LANE_V128_8 => exact absurd rfl h_3
  | VLOAD_LANE_V128_16 => exact absurd rfl h_3
  | VLOAD_LANE_V128_32 => exact absurd rfl h_3
  | VLOAD_LANE_V128_64 => exact absurd rfl h_3
  | VSTORE_LANE_V128_8 => exact absurd rfl h_3
  | VSTORE_LANE_V128_16 => exact absurd rfl h_3
  | VSTORE_LANE_V128_32 => exact absurd rfl h_3
  | VSTORE_LANE_V128_64 => exact absurd rfl h_3
  | VLOAD_V128_ZERO_32 => exact absurd rfl h_3
  | VLOAD_V128_ZERO_64 => exact absurd rfl h_3
  | VCONST_V128 => exact absurd rfl h_3
  | VSHUFFLE_X_I8_16 => exact absurd rfl h_3
  | VSWIZZLOP_X_I8_16_SWIZZLE => exact absurd rfl h_3
  | VSWIZZLOP_X_I8_16_RELAXED_SWIZZLE => exact absurd rfl h_3
  | VSPLAT_X_I8_16 => exact absurd rfl h_3
  | VSPLAT_X_I16_8 => exact absurd rfl h_3
  | VSPLAT_X_I32_4 => exact absurd rfl h_3
  | VSPLAT_X_I64_2 => exact absurd rfl h_3
  | VSPLAT_X_F32_4 => exact absurd rfl h_3
  | VSPLAT_X_F64_2 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I8_16_S => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I8_16_U => exact absurd rfl h_3
  | VREPLACE_LANE_X_I8_16 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I16_8_S => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I16_8_U => exact absurd rfl h_3
  | VREPLACE_LANE_X_I16_8 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I32_4 => exact absurd rfl h_3
  | VREPLACE_LANE_X_I32_4 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_I64_2 => exact absurd rfl h_3
  | VREPLACE_LANE_X_I64_2 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_F32_4 => exact absurd rfl h_3
  | VREPLACE_LANE_X_F32_4 => exact absurd rfl h_3
  | VEXTRACT_LANE_X_F64_2 => exact absurd rfl h_3
  | VREPLACE_LANE_X_F64_2 => exact absurd rfl h_3
  | VRELOP_X_I8_16_EQ => exact absurd rfl h_3
  | VRELOP_X_I8_16_NE => exact absurd rfl h_3
  | VRELOP_X_I8_16_LT_S => exact absurd rfl h_3
  | VRELOP_X_I8_16_LT_U => exact absurd rfl h_3
  | VRELOP_X_I8_16_GT_S => exact absurd rfl h_3
  | VRELOP_X_I8_16_GT_U => exact absurd rfl h_3
  | VRELOP_X_I8_16_LE_S => exact absurd rfl h_3
  | VRELOP_X_I8_16_LE_U => exact absurd rfl h_3
  | VRELOP_X_I8_16_GE_S => exact absurd rfl h_3
  | VRELOP_X_I8_16_GE_U => exact absurd rfl h_3
  | VRELOP_X_I16_8_EQ => exact absurd rfl h_3
  | VRELOP_X_I16_8_NE => exact absurd rfl h_3
  | VRELOP_X_I16_8_LT_S => exact absurd rfl h_3
  | VRELOP_X_I16_8_LT_U => exact absurd rfl h_3
  | VRELOP_X_I16_8_GT_S => exact absurd rfl h_3
  | VRELOP_X_I16_8_GT_U => exact absurd rfl h_3
  | VRELOP_X_I16_8_LE_S => exact absurd rfl h_3
  | VRELOP_X_I16_8_LE_U => exact absurd rfl h_3
  | VRELOP_X_I16_8_GE_S => exact absurd rfl h_3
  | VRELOP_X_I16_8_GE_U => exact absurd rfl h_3
  | VRELOP_X_I32_4_EQ => exact absurd rfl h_3
  | VRELOP_X_I32_4_NE => exact absurd rfl h_3
  | VRELOP_X_I32_4_LT_S => exact absurd rfl h_3
  | VRELOP_X_I32_4_LT_U => exact absurd rfl h_3
  | VRELOP_X_I32_4_GT_S => exact absurd rfl h_3
  | VRELOP_X_I32_4_GT_U => exact absurd rfl h_3
  | VRELOP_X_I32_4_LE_S => exact absurd rfl h_3
  | VRELOP_X_I32_4_LE_U => exact absurd rfl h_3
  | VRELOP_X_I32_4_GE_S => exact absurd rfl h_3
  | VRELOP_X_I32_4_GE_U => exact absurd rfl h_3
  | VRELOP_X_F32_4_EQ => exact absurd rfl h_3
  | VRELOP_X_F32_4_NE => exact absurd rfl h_3
  | VRELOP_X_F32_4_LT => exact absurd rfl h_3
  | VRELOP_X_F32_4_GT => exact absurd rfl h_3
  | VRELOP_X_F32_4_LE => exact absurd rfl h_3
  | VRELOP_X_F32_4_GE => exact absurd rfl h_3
  | VRELOP_X_F64_2_EQ => exact absurd rfl h_3
  | VRELOP_X_F64_2_NE => exact absurd rfl h_3
  | VRELOP_X_F64_2_LT => exact absurd rfl h_3
  | VRELOP_X_F64_2_GT => exact absurd rfl h_3
  | VRELOP_X_F64_2_LE => exact absurd rfl h_3
  | VRELOP_X_F64_2_GE => exact absurd rfl h_3
  | VVUNOP_V128_NOT => exact absurd rfl h_3
  | VVBINOP_V128_AND => exact absurd rfl h_3
  | VVBINOP_V128_ANDNOT => exact absurd rfl h_3
  | VVBINOP_V128_OR => exact absurd rfl h_3
  | VVBINOP_V128_XOR => exact absurd rfl h_3
  | VVTERNOP_V128_BITSELECT => exact absurd rfl h_3
  | VVTESTOP_V128_ANY_TRUE => exact absurd rfl h_3
  | VUNOP_X_I8_16_ABS => exact absurd rfl h_3
  | VUNOP_X_I8_16_NEG => exact absurd rfl h_3
  | VUNOP_X_I8_16_POPCNT => exact absurd rfl h_3
  | VTESTOP_X_I8_16_ALL_TRUE => exact absurd rfl h_3
  | VBITMASK_X_I8_16 => exact absurd rfl h_3
  | VNARROW_X_I8_16_X_I16_8_S => exact absurd rfl h_3
  | VNARROW_X_I8_16_X_I16_8_U => exact absurd rfl h_3
  | VSHIFTOP_X_I8_16_SHL => exact absurd rfl h_3
  | VSHIFTOP_X_I8_16_SHR_S => exact absurd rfl h_3
  | VSHIFTOP_X_I8_16_SHR_U => exact absurd rfl h_3
  | VBINOP_X_I8_16_ADD => exact absurd rfl h_3
  | VBINOP_X_I8_16_ADD_SAT_S => exact absurd rfl h_3
  | VBINOP_X_I8_16_ADD_SAT_U => exact absurd rfl h_3
  | VBINOP_X_I8_16_SUB => exact absurd rfl h_3
  | VBINOP_X_I8_16_SUB_SAT_S => exact absurd rfl h_3
  | VBINOP_X_I8_16_SUB_SAT_U => exact absurd rfl h_3
  | VBINOP_X_I8_16_MIN_S => exact absurd rfl h_3
  | VBINOP_X_I8_16_MIN_U => exact absurd rfl h_3
  | VBINOP_X_I8_16_MAX_S => exact absurd rfl h_3
  | VBINOP_X_I8_16_MAX_U => exact absurd rfl h_3
  | VBINOP_X_I8_16_AVGR_U => exact absurd rfl h_3
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_S => exact absurd rfl h_3
  | VEXTUNOP_X_I16_8_X_I8_16_EXTADD_PAIRWISE_U => exact absurd rfl h_3
  | VUNOP_X_I16_8_ABS => exact absurd rfl h_3
  | VUNOP_X_I16_8_NEG => exact absurd rfl h_3
  | VBINOP_X_I16_8_Q15MULR_SAT_S => exact absurd rfl h_3
  | VBINOP_X_I16_8_ADD => exact absurd rfl h_3
  | VBINOP_X_I16_8_ADD_SAT_S => exact absurd rfl h_3
  | VBINOP_X_I16_8_ADD_SAT_U => exact absurd rfl h_3
  | VBINOP_X_I16_8_SUB => exact absurd rfl h_3
  | VBINOP_X_I16_8_SUB_SAT_S => exact absurd rfl h_3
  | VBINOP_X_I16_8_SUB_SAT_U => exact absurd rfl h_3
  | VBINOP_X_I16_8_MUL => exact absurd rfl h_3
  | VBINOP_X_I16_8_MIN_S => exact absurd rfl h_3
  | VBINOP_X_I16_8_MIN_U => exact absurd rfl h_3
  | VBINOP_X_I16_8_MAX_S => exact absurd rfl h_3
  | VBINOP_X_I16_8_MAX_U => exact absurd rfl h_3
  | VBINOP_X_I16_8_AVGR_U => exact absurd rfl h_3
  | VBINOP_X_I16_8_RELAXED_Q15MULR_S => exact absurd rfl h_3
  | VTESTOP_X_I16_8_ALL_TRUE => exact absurd rfl h_3
  | VBITMASK_X_I16_8 => exact absurd rfl h_3
  | VNARROW_X_I16_8_X_I32_4_S => exact absurd rfl h_3
  | VNARROW_X_I16_8_X_I32_4_U => exact absurd rfl h_3
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_S => exact absurd rfl h_3
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_S => exact absurd rfl h_3
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_LOW_U => exact absurd rfl h_3
  | VCVTOP_X_I16_8_X_I8_16_EXTEND_HIGH_U => exact absurd rfl h_3
  | VSHIFTOP_X_I16_8_SHL => exact absurd rfl h_3
  | VSHIFTOP_X_I16_8_SHR_S => exact absurd rfl h_3
  | VSHIFTOP_X_I16_8_SHR_U => exact absurd rfl h_3
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_S => exact absurd rfl h_3
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_S => exact absurd rfl h_3
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_LOW_U => exact absurd rfl h_3
  | VEXTBINOP_X_I16_8_X_I8_16_EXTMUL_HIGH_U => exact absurd rfl h_3
  | VEXTBINOP_X_I16_8_X_I8_16_RELAXED_DOT_S => exact absurd rfl h_3
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_S => exact absurd rfl h_3
  | VEXTUNOP_X_I32_4_X_I16_8_EXTADD_PAIRWISE_U => exact absurd rfl h_3
  | VUNOP_X_I32_4_ABS => exact absurd rfl h_3
  | VUNOP_X_I32_4_NEG => exact absurd rfl h_3
  | VTESTOP_X_I32_4_ALL_TRUE => exact absurd rfl h_3
  | VBITMASK_X_I32_4 => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_S => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_S => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_LOW_U => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_I16_8_EXTEND_HIGH_U => exact absurd rfl h_3
  | VSHIFTOP_X_I32_4_SHL => exact absurd rfl h_3
  | VSHIFTOP_X_I32_4_SHR_S => exact absurd rfl h_3
  | VSHIFTOP_X_I32_4_SHR_U => exact absurd rfl h_3
  | VBINOP_X_I32_4_ADD => exact absurd rfl h_3
  | VBINOP_X_I32_4_SUB => exact absurd rfl h_3
  | VBINOP_X_I32_4_MUL => exact absurd rfl h_3
  | VBINOP_X_I32_4_MIN_S => exact absurd rfl h_3
  | VBINOP_X_I32_4_MIN_U => exact absurd rfl h_3
  | VBINOP_X_I32_4_MAX_S => exact absurd rfl h_3
  | VBINOP_X_I32_4_MAX_U => exact absurd rfl h_3
  | VEXTBINOP_X_I32_4_X_I16_8_DOT_S => exact absurd rfl h_3
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_S => exact absurd rfl h_3
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_S => exact absurd rfl h_3
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_LOW_U => exact absurd rfl h_3
  | VEXTBINOP_X_I32_4_X_I16_8_EXTMUL_HIGH_U => exact absurd rfl h_3
  | VEXTTERNOP_X_I32_4_X_I8_16_RELAXED_DOT_ADD_S => exact absurd rfl h_3
  | VUNOP_X_I64_2_ABS => exact absurd rfl h_3
  | VUNOP_X_I64_2_NEG => exact absurd rfl h_3
  | VTESTOP_X_I64_2_ALL_TRUE => exact absurd rfl h_3
  | VBITMASK_X_I64_2 => exact absurd rfl h_3
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_S => exact absurd rfl h_3
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_S => exact absurd rfl h_3
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_LOW_U => exact absurd rfl h_3
  | VCVTOP_X_I64_2_X_I32_4_EXTEND_HIGH_U => exact absurd rfl h_3
  | VSHIFTOP_X_I64_2_SHL => exact absurd rfl h_3
  | VSHIFTOP_X_I64_2_SHR_S => exact absurd rfl h_3
  | VSHIFTOP_X_I64_2_SHR_U => exact absurd rfl h_3
  | VBINOP_X_I64_2_ADD => exact absurd rfl h_3
  | VBINOP_X_I64_2_SUB => exact absurd rfl h_3
  | VBINOP_X_I64_2_MUL => exact absurd rfl h_3
  | VRELOP_X_I64_2_EQ => exact absurd rfl h_3
  | VRELOP_X_I64_2_NE => exact absurd rfl h_3
  | VRELOP_X_I64_2_LT_S => exact absurd rfl h_3
  | VRELOP_X_I64_2_GT_S => exact absurd rfl h_3
  | VRELOP_X_I64_2_LE_S => exact absurd rfl h_3
  | VRELOP_X_I64_2_GE_S => exact absurd rfl h_3
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_S => exact absurd rfl h_3
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_S => exact absurd rfl h_3
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_LOW_U => exact absurd rfl h_3
  | VEXTBINOP_X_I64_2_X_I32_4_EXTMUL_HIGH_U => exact absurd rfl h_3
  | VUNOP_X_F32_4_CEIL => exact absurd rfl h_3
  | VUNOP_X_F32_4_FLOOR => exact absurd rfl h_3
  | VUNOP_X_F32_4_TRUNC => exact absurd rfl h_3
  | VUNOP_X_F32_4_NEAREST => exact absurd rfl h_3
  | VUNOP_X_F32_4_ABS => exact absurd rfl h_3
  | VUNOP_X_F32_4_NEG => exact absurd rfl h_3
  | VUNOP_X_F32_4_SQRT => exact absurd rfl h_3
  | VBINOP_X_F32_4_ADD => exact absurd rfl h_3
  | VBINOP_X_F32_4_SUB => exact absurd rfl h_3
  | VBINOP_X_F32_4_MUL => exact absurd rfl h_3
  | VBINOP_X_F32_4_DIV => exact absurd rfl h_3
  | VBINOP_X_F32_4_MIN => exact absurd rfl h_3
  | VBINOP_X_F32_4_MAX => exact absurd rfl h_3
  | VBINOP_X_F32_4_PMIN => exact absurd rfl h_3
  | VBINOP_X_F32_4_PMAX => exact absurd rfl h_3
  | VBINOP_X_F32_4_RELAXED_MIN => exact absurd rfl h_3
  | VBINOP_X_F32_4_RELAXED_MAX => exact absurd rfl h_3
  | VTERNOP_X_F32_4_RELAXED_MADD => exact absurd rfl h_3
  | VTERNOP_X_F32_4_RELAXED_NMADD => exact absurd rfl h_3
  | VUNOP_X_F64_2_CEIL => exact absurd rfl h_3
  | VUNOP_X_F64_2_FLOOR => exact absurd rfl h_3
  | VUNOP_X_F64_2_TRUNC => exact absurd rfl h_3
  | VUNOP_X_F64_2_NEAREST => exact absurd rfl h_3
  | VUNOP_X_F64_2_ABS => exact absurd rfl h_3
  | VUNOP_X_F64_2_NEG => exact absurd rfl h_3
  | VUNOP_X_F64_2_SQRT => exact absurd rfl h_3
  | VBINOP_X_F64_2_ADD => exact absurd rfl h_3
  | VBINOP_X_F64_2_SUB => exact absurd rfl h_3
  | VBINOP_X_F64_2_MUL => exact absurd rfl h_3
  | VBINOP_X_F64_2_DIV => exact absurd rfl h_3
  | VBINOP_X_F64_2_MIN => exact absurd rfl h_3
  | VBINOP_X_F64_2_MAX => exact absurd rfl h_3
  | VBINOP_X_F64_2_PMIN => exact absurd rfl h_3
  | VBINOP_X_F64_2_PMAX => exact absurd rfl h_3
  | VBINOP_X_F64_2_RELAXED_MIN => exact absurd rfl h_3
  | VBINOP_X_F64_2_RELAXED_MAX => exact absurd rfl h_3
  | VTERNOP_X_F64_2_RELAXED_MADD => exact absurd rfl h_3
  | VTERNOP_X_F64_2_RELAXED_NMADD => exact absurd rfl h_3
  | VTERNOP_X_I8_16_RELAXED_LANESELECT => exact absurd rfl h_3
  | VTERNOP_X_I16_8_RELAXED_LANESELECT => exact absurd rfl h_3
  | VTERNOP_X_I32_4_RELAXED_LANESELECT => exact absurd rfl h_3
  | VTERNOP_X_I64_2_RELAXED_LANESELECT => exact absurd rfl h_3
  | VCVTOP_X_F32_4_X_F64_2_DEMOTE_ZERO => exact absurd rfl h_3
  | VCVTOP_X_F64_2_X_F32_4_PROMOTE_LOW => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_S => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F32_4_TRUNC_SAT_U => exact absurd rfl h_3
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_S => exact absurd rfl h_3
  | VCVTOP_X_F32_4_X_I32_4_CONVERT_U => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_S_ZERO => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F64_2_TRUNC_SAT_U_ZERO => exact absurd rfl h_3
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_S => exact absurd rfl h_3
  | VCVTOP_X_F64_2_X_I32_4_CONVERT_LOW_U => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_S => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F32_4_RELAXED_TRUNC_U => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_S_ZERO => exact absurd rfl h_3
  | VCVTOP_X_I32_4_X_F64_2_RELAXED_TRUNC_U_ZERO => exact absurd rfl h_3

end Wasm.Binary
