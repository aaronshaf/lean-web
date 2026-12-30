import Codecs.C.Gen.Narrative.Index
import Codecs.C.Gen.Vp8.Index

/-!
# What RFC 6386 shows twice

Its §20 is a program, and the sections before it show most of the same algorithms in C of their own. "Regardless of the chosen presentation, the calculation effected by any of the algorithms described here is identical
to that effected by the corresponding portion of the reference decoder." (RFC 6386 §6) Both are functions of Lean here (`Codecs.C.Vp8`, `Codecs.C.Narrative`), so it can be asked: each pair gets the same bytes that nobody
chose, each side in a memory of its own, and has to give the same numbers.
-/

namespace Codecs.C.NarrativeTest

/-! ## The memory of both, and what they get -/

/-- Where functions have their variables, a record that is asked for, and where the bytes of the input begin: all behind what is there from the beginning. -/
def stack : UInt32 := 0x18000
def own : UInt32 := 0x1C000
def input : UInt32 := 0x20000

/-- What a function gives in a memory with the variables that stay, or why it ends. -/
def run {α : Type} (statics : ByteArray) (f : M α) : Except Stop α := match f (statics ++ zeros (0x20000 - statics.size)) with
  | .ok value _ => .ok value
  | .error why _ => .error why

/-- Bytes that nobody chose, always the same ones for a seed. -/
def noise (seed size : Nat) : ByteArray := go size (seed * 7919 + 1) .empty
where
  go : (more state : Nat) → ByteArray → ByteArray
    | 0, _, out => out
    | more + 1, state, out => let state := (state * 1103515245 + 12345) % 2 ^ 31; go more state (out.push (state / 2 ^ 16).toUInt8)

/-- The `i`-th number of some noise, of two bytes, between two others. -/
def pick (noise : ByteArray) (i : Nat) (low high : Int) : Int := low + (noise[2 * i]!.toNat + 256 * noise[2 * i + 1]!.toNat : Nat) % (high - low + 1)

def bits (value : Int) : UInt32 := (Int32.ofInt value).toUInt32

/-- Something for each number below another. -/
def each (count : Nat) (f : Nat → M Unit) : M Unit := (List.range count).forM f

def write (to : UInt32) (bytes : ByteArray) : M Unit := each bytes.size fun i => put8 (to + i.toUInt32) bytes[i]!.toUInt32
def write16 (to : UInt32) (values : List Int) : M Unit := values.zipIdx.forM fun (value, i) => put16 (to + 2 * i.toUInt32) (bits value)
def write32 (to : UInt32) (values : List Int) : M Unit := values.zipIdx.forM fun (value, i) => put32 (to + 4 * i.toUInt32) (bits value)

def bytes (at_ : UInt32) (count : Nat) : M (List Int) := (List.range count).mapM fun i => return (← u8 (at_ + i.toUInt32)).toInt
def signedBytes (at_ : UInt32) (count : Nat) : M (List Int) := (List.range count).mapM fun i => return (← s8 (at_ + i.toUInt32)).toInt
def shorts (at_ : UInt32) (count : Nat) : M (List Int) := (List.range count).mapM fun i => return (← s16 (at_ + 2 * i.toUInt32)).toInt
def ints (at_ : UInt32) (count : Nat) : M (List Int) := (List.range count).mapM fun i => return (← s32 (at_ + 4 * i.toUInt32)).toInt

/-- An algorithm that both have: what each makes of the same noise, as numbers. -/
structure Pair where
  name : String
  size : Nat
  program : ByteArray → M (List Int)
  narrative : ByteArray → M (List Int)

/-- Both with a decoder of bools that begins with the noise. -/
def ofBools (name : String) (size : Nat) (program narrative : (noise : ByteArray) → (decoder : UInt32) → M (List Int)) : Pair where
  name; size
  program noise := do write input noise; Vp8.init_bool_decoder own input noise.size.toUInt32; program noise own
  narrative noise := do write input noise; Narrative.init_bool_decoder own input; narrative noise own

/-- The same some times. -/
def times (count : Nat) (f : Nat → M (List Int)) : M (List Int) := return (← (List.range count).mapM f).flatten

def one (f : M Int32) : M (List Int) := return [(← f).toInt]

/-! ## Bools and trees (§7, §8, §11, §16) -/

def bools : Pair := ofBools "bools, with every probability" 700
  (fun noise d => times 400 fun i => one <| Vp8.bool_get d noise[200 + i]!.toUInt32.toInt32)
  fun noise d => times 400 fun i => one <| Narrative.read_bool d noise[200 + i]!

def literals : Pair := ofBools "numbers of 0 to 16 bits" 300
  (fun _ d => times 34 fun i => one <| Vp8.bool_get_uint d (i % 17).toInt32)
  fun _ d => times 34 fun i => return [(← Narrative.read_literal d (i % 17).toInt32).toInt32.toInt]

/-- What the encoder of §7.3 writes, by the noise: bools, each with its probability, but 0. -/
def written (noise : ByteArray) : M Unit := do
  Narrative.init_bool_encoder stack input
  each 300 fun i => Narrative.write_bool stack (max 1 noise[i]!) (if noise[300 + i]! < 128 then 0 else 1)
  Narrative.flush_bool_encoder stack

def encoded : Pair where
  name := "bools that were encoded"
  size := 600
  program noise := do
    -- The encoder is only in the narrative, so its bytes come from there.
    let made := match run Narrative.statics (do written noise; bytes input 600) with | .ok made => made | .error _ => []
    write input ⟨(made.map fun b => b.toNat.toUInt8).toArray⟩
    Vp8.init_bool_decoder own input 600
    times 300 fun i => one <| Vp8.bool_get own (max 1 noise[i]!).toUInt32.toInt32
  narrative noise := return (List.range 300).map fun i => if noise[300 + i]! < 128 then 0 else 1

def keyModes : Pair := ofBools "the modes of key frames" 400
  (fun noise d => times 40 fun i => do
    let tree (t p : UInt32) := one <| Vp8.bool_read_tree d t p
    let (a, l) := ((noise[i]!.toNat % 10).toUInt32, (noise[40 + i]!.toNat % 10).toUInt32)
    return (← tree Vp8.kf_y_mode_tree Vp8.kf_y_mode_probs) ++ (← tree Vp8.b_mode_tree (Vp8.kf_b_mode_probs + a * 90 + l * 9)) ++ (← tree Vp8.uv_mode_tree Vp8.kf_uv_mode_probs))
  fun noise d => times 40 fun i => do
    let (a, l) := ((noise[i]!.toNat % 10).toInt32, (noise[40 + i]!.toNat % 10).toInt32)
    return (← one <| Narrative.read_kf_ymode d) ++ (← one <| Narrative.read_kf_bmode d a l) ++ (← one <| Narrative.read_kf_uv_mode d)

def otherModes : Pair := ofBools "the modes of other frames" 400
  (fun _ d => do
    fill stack 128 4
    times 40 fun _ => do
      let tree (t p : UInt32) := one <| Vp8.bool_read_tree d t p
      return (← tree Vp8.y_mode_tree stack) ++ (← tree Vp8.y_mode_tree Vp8.k_default_y_mode_probs) ++ (← tree Vp8.b_mode_tree Vp8.default_b_mode_probs) ++
        (← tree Vp8.uv_mode_tree Vp8.k_default_uv_mode_probs))
  fun _ d => times 40 fun _ => do
    let tree (t p : UInt32) := one <| Narrative.treed_read d t p
    return (← one <| Narrative.read_ymode d) ++ (← tree Narrative.ymode_tree Narrative.ymode_prob) ++ (← tree Narrative.bmode_tree Narrative.bmode_prob) ++
      (← tree Narrative.uv_mode_tree Narrative.uv_mode_prob)

/-- One of the four segments, by three probabilities. -/
def segments : Pair := ofBools "the segment of a macroblock" 200
  (fun noise d => do
    write32 (stack + Vp8.vp8_segment_hdr.tree_probs) ((List.range 3).map fun i => (noise[i]!.toNat : Int))
    times 60 fun _ => one <| Vp8.read_segment_id d stack)
  fun noise d => do
    write stack (noise.extract 0 3)
    times 60 fun _ => one <| Narrative.treed_read d Narrative.mb_segment_tree stack

/-! ## Headers (§9, §13.4, §17.2, §19) -/

/-- The three and the ten bytes in front of a frame. `key_frame` of §19.1 is the bit itself, which is 0 for a key frame (erratum 5534). -/
def tag (noise : ByteArray) : ByteArray := ⟨#[noise[0]!, noise[1]!, noise[2]!, 0x9d, 0x01, 0x2a, noise[3]!, noise[4]! ||| 1, noise[5]!, noise[6]! ||| 1]⟩

def tags : Pair where
  name := "what stands in front of a frame"
  size := 8
  program noise := do
    write input (tag noise)
    let code ← Vp8.vp8_parse_frame_header input 0xFFFFFF own
    let field (at_ : UInt32) : M Int := return (← u32 (own + at_)).toNat
    let isKey ← field Vp8.vp8_frame_hdr.is_keyframe
    let size ← if isKey = 1 then ints (own + Vp8.vp8_frame_hdr.kf) 4 else pure []
    let [w, h, scaleW, scaleH] := size | return [code.toNat, isKey, (← field Vp8.vp8_frame_hdr.version) + 4 * (← field Vp8.vp8_frame_hdr.is_experimental), ← field Vp8.vp8_frame_hdr.is_shown, ← field Vp8.vp8_frame_hdr.part0_sz]
    return [code.toNat, isKey, (← field Vp8.vp8_frame_hdr.version) + 4 * (← field Vp8.vp8_frame_hdr.is_experimental), ← field Vp8.vp8_frame_hdr.is_shown, ← field Vp8.vp8_frame_hdr.part0_sz, w, scaleW, h, scaleH, w, scaleW, h, scaleH]
  narrative noise := do
    write input (tag noise)
    put32 own input
    Narrative.frame_tag own (own + 64)
    let [bit, version, shown, size] ← ints (own + 64) 4 | return []
    let code ← Narrative.start_code own
    let known := [code.toInt, 1 - bit, version, shown, size]
    if bit = 1 then return known
    Narrative.size_and_scale own (own + 64)
    Narrative.size_of_frame (own + 96) (input + 3)
    return known ++ (← ints (own + 64) 4) ++ (← ints (own + 96) 4)

def quantizers : Pair := ofBools "the indices of the quantizers" 40
  (fun _ d => do
    Vp8.decode_quantizer_header stack d (stack + 256)
    return (← ints (stack + 256) 1) ++ (← ints (stack + 256 + Vp8.vp8_quant_hdr.y1_dc_delta_q) 5))
  fun _ d => do Narrative.quant_indices d; ints Narrative.yac_qi 6

/-- The part of the header with all probabilities: those of the coefficients, of skipped macroblocks, of the modes and of the vectors. What stands between the two updates that §13.4 and §17.2 show is a table of §9.10. -/
def probabilities : Pair := ofBools "the updates of the probabilities" 1500
  (fun _ d => do
    let header := stack + 256
    copy (header + Vp8.vp8_entropy_hdr.coeff_probs) Vp8.k_default_coeff_probs 1056
    copy (header + Vp8.vp8_entropy_hdr.mv_probs) Vp8.k_default_mv_probs 38
    copy (header + Vp8.vp8_entropy_hdr.y_mode_probs) Vp8.k_default_y_mode_probs 4
    copy (header + Vp8.vp8_entropy_hdr.uv_mode_probs) Vp8.k_default_uv_mode_probs 3
    let ctx := own + 0x1000
    Vp8.decode_entropy_header ctx d header
    return (← bytes (header + Vp8.vp8_entropy_hdr.coeff_probs) 1056) ++ (← bytes (header + Vp8.vp8_entropy_hdr.mv_probs) 38) ++
      (← bytes (header + Vp8.vp8_entropy_hdr.y_mode_probs) 4) ++ (← bytes (header + Vp8.vp8_entropy_hdr.uv_mode_probs) 3))
  fun _ d => do
    copy Narrative.coeff_probs Narrative.default_coeff_probs 1056
    copy Narrative.mvc Narrative.default_mv_context 38
    let flag : M Bool := return (← Narrative.read_bool d 128) != 0
    let new (at_ : UInt32) : M Unit := do put8 at_ (← Narrative.read_literal d 8)
    Narrative.update_coeff_probs d
    if ← flag then new stack
    new stack; new stack; new stack
    if ← flag then each 4 fun i => new (Narrative.ymode_prob + i.toUInt32)
    if ← flag then each 3 fun i => new (Narrative.uv_mode_prob + i.toUInt32)
    Narrative.update_mvcontexts d
    return (← bytes Narrative.coeff_probs 1056) ++ (← bytes Narrative.mvc 38) ++ (← bytes Narrative.ymode_prob 4) ++ (← bytes Narrative.uv_mode_prob 3)

/-! ## Prediction inside of a frame (§12) -/

/-- Pixels in rows of 32, and a subblock or a block of a macroblock in the middle. -/
def middle : UInt32 := input + 32 * 8 + 8

def subblocks : Pair where
  name := "the ten modes of a subblock"
  size := 32 * 20
  program noise := times 10 fun mode => do
    write input noise
    match mode with
    | 0 => Vp8.predict_dc_nxn middle 32 4
    | 1 => Vp8.predict_tm_4x4 middle 32
    | 2 => Vp8.predict_ve_4x4 middle 32
    | 3 => Vp8.predict_he_4x4 middle 32
    | 4 => Vp8.predict_ld_4x4 middle 32
    | 5 => Vp8.predict_rd_4x4 middle 32
    | 6 => Vp8.predict_vr_4x4 middle 32
    | 7 => Vp8.predict_vl_4x4 middle 32
    | 8 => Vp8.predict_hd_4x4 middle 32
    | _ => Vp8.predict_hu_4x4 middle 32
    return (← times 4 fun row => bytes (middle + 32 * row.toUInt32) 4) ++ [77, 77, 77, 77]
  narrative noise := times 10 fun mode => do
    write input noise
    -- The column to the left stands in a row there, behind the pixel above it.
    each 5 fun i => do put8 (own + i.toUInt32) (← u8 (middle + 32 * i.toUInt32 - 33)).toUInt32
    fill (own + 16) 77 32; Narrative.subblock_intra_predict stack (own + 16) (middle - 32) (own + 1) mode.toUInt32
    bytes (own + 16) 20

def chroma : Pair where
  name := "TM_PRED for chroma"
  size := 32 * 20
  program noise := do
    write input noise
    Vp8.predict_tm_8x8 middle 32
    times 8 fun row => bytes (middle + 32 * row.toUInt32) 8
  narrative noise := do
    write input noise
    each 8 fun i => do put8 (own + i.toUInt32) (← u8 (middle + 32 * i.toUInt32 - 1)).toUInt32
    Narrative.TMpred (own + 16) (middle - 32) own (← u8 (middle - 33)).toUInt32.toUInt8
    bytes (own + 16) 64

/-! ## Coefficients (§13, §14) -/

/-- From an inner node of a tree on, as `treed_read` goes from its root. -/
def readFrom (d t p : UInt32) : (fuel : Nat) → (node : Int32) → M Int32
  | 0, _ => throw .endless
  | fuel + 1, node => do
    let bool ← Narrative.read_bool d (← u8 (p + (node >>> 1).toUInt32)).toUInt32.toUInt8
    let next ← s8 (t + (node + bool).toUInt32)
    if 0 < next then readFrom d t p fuel next else return -next

/-- The pseudo-code of §13.3 for one block, whose words between two stars are done here: the coefficients, and whether there are any. The planes have the numbers of the list above it, and a branch is skipped only behind a 0
(`docs/spec-issues/rfc6386-slips-of-the-narrative.md`). -/
def block (d : UInt32) (plane neighbors : Nat) : M (List Int × Bool) := do
  let zigzag := [0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15]
  let extra := [(5, Narrative.Pcat1), (7, Narrative.Pcat2), (11, Narrative.Pcat3), (19, Narrative.Pcat4), (35, Narrative.Pcat5), (67, Narrative.Pcat6)]
  let mut out : List Int := .replicate 16 0
  let mut context := neighbors
  let mut wasZero := false
  let mut has := false
  for i in [if plane = 0 then 1 else 0:16] do
    let band := (← s32 (Narrative.coeff_bands + 4 * i.toUInt32)).toNatClampNeg
    let p := Narrative.default_coeff_probs + (((plane * 8 + band) * 3 + context) * 11).toUInt32
    let token ← readFrom d Narrative.coeff_tree p 12 (if wasZero then 2 else 0)
    if token = 11 then break
    let value : Int32 ← match extra[token.toNatClampNeg - 5]? with
      | some (base, table) => if token < 5 then pure token else (fun offset => (base + offset).toInt32) <$> Narrative.DCTextra d table
      | none => pure token
    if value ≠ 0 then
      has := true
      out := out.set zigzag[i]! (← Narrative.with_sign d value).toInt
    context := min 2 value.toNatClampNeg
    wasZero := value = 0
  return (out, has)

/-- Which of the blocks to the left and above count for a block (§13.3): one for each row or column of its plane. -/
def neighborsOf (i : Nat) : Nat × Nat :=
  if i < 16 then (i / 4, i % 4) else if i < 24 then (4 + 2 * ((i - 16) / 4) + (i - 16) % 4 / 2, 4 + 2 * ((i - 16) / 4) + i % 2) else (8, 8)

/-- The coefficients of a macroblock, with and without a block Y2, and what is known of its blocks then. -/
def coefficients : Pair := ofBools "the coefficients of a macroblock" 6000
  (fun noise d => times 4 fun turn => do
    let (left, above, factor, tokens) := (own + 256, own + 512, own + 768, own + 1024)
    let around := (List.range 18).map fun i => (noise[turn * 18 + i]!.toNat % 2 : Int)
    write32 left (around.take 9); write32 above (around.drop 9); write16 factor (.replicate 8 1); fill tokens 0 800
    let _ ← Vp8.decode_mb_tokens d left above tokens (if turn % 2 = 0 then 0 else 4) Vp8.k_default_coeff_probs factor
    return (← shorts tokens 400) ++ (← ints left 9) ++ (← ints above 9))
  fun noise d => times 4 fun turn => do
    let mut around := (List.range 18).map fun i => (noise[turn * 18 + i]!.toNat % 2 : Int)
    let mut out : List (List Int) := .replicate 25 (.replicate 16 0)
    let hasY2 := turn % 2 = 0
    for i in (if hasY2 then [24] else []) ++ .range 24 do
      let (l, a) := neighborsOf i
      let (values, has) ← block d (if i = 24 then 1 else if 16 ≤ i then 2 else if hasY2 then 0 else 3) (around[l]! + around[9 + a]!).toNat
      out := out.set i values
      let flag : Int := if has then 1 else 0
      around := (around.set l flag).set (9 + a) flag
    return out.flatten ++ around

/-- Sixteen coefficients, small ones and as large as they can be. -/
def shortsOf (noise : ByteArray) (most : Int) : List Int := (List.range 16).map fun i => pick noise i (-most) most

def walsh (most : Int) : Pair where
  name := s!"the inverse Walsh-Hadamard transform, up to {most}"
  size := 32
  program noise := do write16 input (shortsOf noise most); fill own 77 64; Vp8.vp8_dixie_walsh input own; shorts own 24
  narrative noise := do write16 input (shortsOf noise most); fill own 77 64; Narrative.vp8_short_inv_walsh4x4_c input own; shorts own 24

def walshOfOne : Pair where
  name := "the same with one coefficient"
  size := 32
  program noise := times 16 fun i => do write16 input [pick noise i (-32768) 32767]; fill own 77 64; Vp8.vp8_dixie_walsh input own; shorts own 24
  narrative noise := times 16 fun i => do write16 input [pick noise i (-32768) 32767]; fill own 77 64; Narrative.vp8_short_inv_walsh4x4_1_c input own; shorts own 24

/-- The program adds what the transform gives to the prediction at once (§14.5). -/
def cosine (most : Int) : Pair where
  name := s!"the inverse cosine transform, up to {most}"
  size := 48
  program noise := do
    write16 input (shortsOf noise most); write (own + 64) (noise.extract 32 48)
    Vp8.vp8_dixie_idct_add stack own (own + 64) 4 input
    bytes own 16
  narrative noise := do
    write16 input (shortsOf noise most)
    fill (own + 32) 77 16
    Narrative.short_idct4x4llm_c input own 8
    -- Nothing is written behind the sixteen.
    if (← bytes (own + 32) 16).any (· ≠ 77) then return []
    (← shorts own 16).zipIdx.mapM fun (residue, i) => return ((← Narrative.clamp255 (Int32.ofInt (noise[32 + i]!.toNat + residue))).toNat : Int)

/-! ## The loop filter (§15) -/

/-- Numbers that are brought into 8 bits, with a sign and without one: all from -600 to 600. -/
def clamps : Pair where
  name := "numbers in 8 bits"
  size := 1
  program _ := times 1201 fun n => do
    let v : Int32 := n.toInt32 - 600
    return [(← Vp8.saturate_int8 v).toInt, (← Vp8.saturate_uint8 v).toInt]
  narrative _ := times 1201 fun n => do
    let v : Int32 := n.toInt32 - 600
    return [(← Narrative.c v).toInt, ((← Narrative.clamp255 v).toNat : Int)]

/-- A level from 0 to 63 and a sharpness from 0 to 7, and whether a frame is a key frame: all of them. -/
def limits : Pair where
  name := "the limits of the loop filter"
  size := 1
  program _ := times 1024 fun n => do
    let ctx := own + 0x1000
    put32 (ctx + Vp8.vp8_decoder_ctx.loopfilter_hdr + Vp8.vp8_loopfilter_hdr.level) (n / 16).toUInt32
    put32 (ctx + Vp8.vp8_decoder_ctx.loopfilter_hdr + Vp8.vp8_loopfilter_hdr.sharpness) (n / 2 % 8).toUInt32
    put32 (ctx + Vp8.vp8_decoder_ctx.frame_hdr + Vp8.vp8_frame_hdr.is_keyframe) (n % 2).toUInt32
    Vp8.calculate_filter_parameters ctx input own (own + 4) (own + 8)
    let [level, interior, variance] ← ints own 3 | return []
    -- The program gives the filters a level, and they make the limit of an edge of it (§20.6).
    return [(level + 2) * 2 + interior, level * 2 + interior, interior, variance]
  narrative _ := times 1024 fun n => do
    let (level, sharpness, isKey) := ((n / 16).toInt32, (n / 2 % 8).toInt32, (n % 2).toInt32)
    let interior ← Narrative.interior_limit_of level sharpness
    Narrative.edge_limits level interior own
    return (← bytes own 2) ++ [interior.toInt, (← Narrative.hev_threshold_of isKey level).toInt]

/-- Sixteen rows of 32 pixels that are not far from each other, for else no filter does anything. -/
def soft (noise : ByteArray) : ByteArray :=
  let spread := if noise[0]! < 160 then 1 + noise[0]!.toNat % 3 else noise[0]!.toNat % 60 + 2
  -- Most have a step in the middle, for the wide filter is made for these.
  let step (row : Nat) := if noise[1]! < 192 then (noise[2]!.toNat + 4 * row) % 64 else 0
  ⟨.ofFn fun i : Fin 512 => (40 + noise[1 + i.val / 32]!.toNat % 160 + noise[32 + i.val]!.toNat % spread + if i.val % 32 < 16 then 0 else step (i.val / 32)).toUInt8⟩

def edge (n : Nat) : UInt32 := input + 32 * n.toUInt32 + 16

def simple : Pair where
  name := "the simple filter"
  size := 560
  program noise := do
    write input (soft noise)
    Vp8.filter_v_edge_simple (edge 0) 32 (pick noise 270 0 193).toInt32
    bytes input 512
  narrative noise := do
    write input (soft noise)
    each 16 fun n => Narrative.simple_segment (pick noise 270 0 193).toNat.toUInt8 (edge n - 2) (edge n - 1) (edge n) (edge n + 1)
    bytes input 512

/-- The normal filter at an edge between macroblocks, or at one inside of them. -/
def normal (isInside : Bool) : Pair where
  name := if isInside then "the normal filter inside of macroblocks" else "the normal filter between macroblocks"
  size := 560
  program noise := do
    write input (soft noise)
    let (level, interior, variance) := (pick noise 270 0 65, pick noise 271 1 63, pick noise 272 0 3)
    (if isInside then Vp8.filter_subblock_v_edge else Vp8.filter_mb_v_edge) (edge 0) 32 level.toInt32 interior.toInt32 variance.toInt32 2
    bytes input 512
  narrative noise := do
    write input (soft noise)
    let (level, interior, variance) := (pick noise 270 0 65, pick noise 271 1 63, pick noise 272 0 3)
    each 16 fun n => (if isInside then Narrative.subblock_filter else Narrative.MBfilter) variance.toNat.toUInt8 interior.toNat.toUInt8 (level * 2 + interior).toNat.toUInt8
      (edge n - 4) (edge n - 3) (edge n - 2) (edge n - 1) (edge n) (edge n + 1) (edge n + 2) (edge n + 3)
    bytes input 512

/-! ## Vectors (§16, §17, §18) -/

/-- A vector as the narrative has it, its row first, and as the program has it, its column first. -/
def vectors (noise : ByteArray) (i count : Nat) (most : Int) (isRowFirst : Bool) : List Int := (List.range count).flatMap fun n =>
  -- Many are 0 or the same as another one, for that is what these algorithms ask.
  let kind := noise[i + n]!.toNat % 4
  let (row, col) := if kind = 0 then (0, 0) else if kind = 1 then (24, -40) else (pick noise (i + 20 + 2 * n) (-most) most, pick noise (i + 21 + 2 * n) (-most) most)
  if isRowFirst then [row, col] else [col, row]

/-- The three macroblocks around one: their frames, 0 for one that is predicted inside of its own, their modes and their vectors; with the two signs of the frames, and how far away the edges are. -/
def around : Pair where
  name := "the vectors around a macroblock"
  size := 200
  program noise := do
    let (left, this, above) := (input + 76, input + 152, input + 76 * 8)
    let vector := vectors noise 0 3 2000 false
    for (at_, i) in [(above, 0), (left, 1), (above - 76, 2)] do
      put8 at_ (if noise[100 + i]! < 80 then 9 else 5)
      put8 (at_ + 1) ((noise[110 + i]! % 4).toUInt32 * 4)
      write16 (at_ + Vp8.mb_base_info.mv) (vector.extract (2 * i) (2 * i + 2))
    let frame := 1 + noise[120]!.toNat % 3
    put8 (this + 1) (4 * frame.toUInt32)
    write32 own [0, 0, (noise[121]!.toNat % 2 : Nat), (noise[122]!.toNat % 2 : Nat)]
    Vp8.find_near_mvs stack this left above own (own + 32) (own + 64)
    let edges := (List.range 4).map fun i => pick noise (80 + i) 0 1500
    write32 (own + 96) [-edges[0]! - 128, edges[1]! + 128, -edges[2]! - 128, edges[3]! + 128]
    times 3 (fun i => do Vp8.clamp_mv stack (own + 128) (own + 32 + 4 * i.toUInt32) (own + 96); return (← shorts (own + 128) 2).reverse) >>= fun all => return all ++ (← ints (own + 64) 4)
  narrative noise := do
    let (here, stride) := (input + 12 * 40, 20)
    let vector := vectors noise 0 3 2000 true
    for (at_, i) in [(here - 12 * stride, 0), (here - 12, 1), (here - 12 * stride - 12, 2)] do
      write16 (at_ + Narrative.MODE_INFO.mbmi.mv) (vector.extract (2 * i) (2 * i + 2))
      put32 (at_ + Narrative.MODE_INFO.mbmi.ref_frame) (noise[110 + i]! % 4).toUInt32
      put32 (at_ + Narrative.MODE_INFO.mbmi.mode) (if noise[100 + i]! < 80 then 9 else 5)
    let frame := 1 + noise[120]!.toNat % 3
    write32 own [0, 0, (noise[121]!.toNat % 2 : Nat), (noise[122]!.toNat % 2 : Nat)]
    let edges := (List.range 4).map fun i => pick noise (80 + i) 0 1500
    write32 (own + 96) [stride.toNat, -edges[0]!, edges[1]!, -edges[2]!, edges[3]!]
    Narrative.vp8_find_near_mvs stack (own + 96) here (own + 132) (own + 136) (own + 128) (own + 64) frame.toInt32 own
    return (← shorts (own + 128) 6) ++ (← ints (own + 64) 4)

/-- The mode of a macroblock by what was counted around it. -/
def modes : Pair := ofBools "the mode by the vectors around" 200
  (fun noise d => times 30 fun i => do
    each 4 fun n => do put8 (stack + n.toUInt32) (← u8 (Vp8.mv_counts_to_probs + 4 * (noise[4 * i + n]! % 6).toUInt32 + n.toUInt32)).toUInt32
    one <| Vp8.bool_read_tree d Vp8.mv_ref_tree stack)
  fun noise d => times 30 fun i => do
    write32 (stack + 16) ((List.range 4).map fun n => (noise[4 * i + n]!.toNat % 6 : Nat))
    one do Narrative.read_mv_ref d (← Narrative.vp8_mv_ref_probs stack (stack + 16))

def splits : Pair := ofBools "how a macroblock is split, and the vectors of its parts" 400
  (fun noise d => times 60 fun i => do
    write16 (stack + 64) (vectors noise i 2 100 false)
    return (← one <| Vp8.bool_read_tree d Vp8.split_mv_tree Vp8.split_mv_probs) ++ [((← Vp8.submv_ref stack d (stack + 64) (stack + 68)).toNat : Int)])
  fun noise d => times 60 fun i => do
    write16 (stack + 64) (vectors noise i 2 100 true)
    return (← one <| Narrative.read_partition d) ++ (← one do Narrative.read_sub_mv_ref d (← Narrative.vp8_mvCont (stack + 64) (stack + 68)))

/-- The program has every vector doubled (§18.1). -/
def newVectors : Pair := ofBools "vectors that are written out" 900
  (fun _ d => times 60 fun _ => do Vp8.read_mv d stack Vp8.k_default_mv_probs; return (← shorts stack 2).reverse)
  fun _ d => do
    copy Narrative.mvc Narrative.default_mv_context 38
    times 60 fun _ => do Narrative.read_mv stack (stack + 16) d; return (← shorts (stack + 16) 2).map (2 * ·)

/-- The vector of a block of chroma by those of the four blocks of luma that it covers, with and without its fraction. -/
def chromaVectors : Pair where
  name := "the vectors of chroma"
  size := 300
  program noise := times 8 fun n => do
    write16 (input + Vp8.mb_info.split) (vectors noise 0 16 2046 false)
    Vp8.calculate_chroma_splitmv stack own input ([0, 2, 8, 10][n % 4]!) (n / 4).toInt32
    return (← shorts own 2).reverse
  narrative noise := times 8 fun n => do
    let all := (vectors noise 0 16 2046 true).toArray
    let of (part : Nat) := let b := [0, 2, 8, 10][n % 4]!; let at_ (k : Nat) := Int32.ofInt all[2 * (b + k) + part]!; Narrative.avg (at_ 0) (at_ 1) (at_ 4) (at_ 5)
    let (row, col) := (← of 0, ← of 1)
    if n < 4 then return [row.toInt, col.toInt]
    Narrative.whole_pixels row col own
    ints own 2

/-- A block between the pixels: both filters, at each of the 64 places. -/
def between (isBicubic : Bool) : Pair where
  name := if isBicubic then "pixels between others, with six taps" else "pixels between others, with two taps"
  size := 32 * 20
  program noise := do
    write input noise
    times 64 fun n => do
      Vp8.sixtap_2d stack own 4 middle 32 4 4 (n % 8).toInt32 (n / 8).toInt32 (if isBicubic then Vp8.sixtap_filters else Vp8.bilinear_filters)
      bytes own 16
  narrative noise := do
    write input noise
    times 64 fun n => do
      -- Two rows above the block and three below it are for the vertical filter.
      Narrative.Hinterp stack (middle - 2 * 32) 32 (n % 8).toUInt32 (if isBicubic then 1 else 0)
      Narrative.Vinterp own (stack + 2 * 4) (n / 8).toUInt32 (if isBicubic then 1 else 0)
      bytes own 16

/-! ## All of it -/

/-- Every algorithm that the sections before the program show, but the encoder and what has no part of its own in the program: `read_signed_literal`, which nothing calls, is in no pair. -/
def pairs : List Pair := [bools, literals, encoded, keyModes, otherModes, segments, tags, quantizers, probabilities, subblocks, chroma, coefficients, walsh 9, walsh 2048, walsh 32767, walshOfOne, cosine 9, cosine 2048, cosine 32767, clamps, limits, simple,
  normal true, normal false, around, modes, splits, newVectors, chromaVectors, between true, between false]

/-- Whether both sides give the same for some noise, and do not end before. -/
def Pair.agrees (p : Pair) (seed : Nat) : Bool :=
  let noise := noise seed p.size
  match run Vp8.statics (p.program noise), run Narrative.statics (p.narrative noise) with
  | .ok one, .ok other => one == other && !one.isEmpty
  | _, _ => false

/-- The pairs that differ for one of so many seeds. -/
def differing (seeds : Nat) : List (String × Nat) := pairs.flatMap fun p => (List.range seeds).filterMap fun seed => if p.agrees seed then none else some (p.name, seed)

/-- spec 068 FR8: what the sections before the program show gives the same numbers as the program, for the same bytes, with the corrections of both. -/
def what_is_shown_twice_is_the_same : Bool := differing 60 == []
#guard what_is_shown_twice_is_the_same

end Codecs.C.NarrativeTest
