import Compression.Allowed
import Compression.Deflate.Laws
import Compression.Writer

/-!
# What a compressor may write in DEFLATE (RFC 1951)

"The compressor terminates a block when it determines that starting a new block with fresh trees would be useful, or when the
block size fills up the compressor's block buffer" (§4), and how it finds what it copies is up to it as well. So what a compressor
writes is a choice, and here is what it chooses among: `Compresses` holds between an input and a series of bits exactly when the
bits are blocks for the input as §3.2.3 to §3.2.7 have them, and `compressed_streams_decode` says that each of them decodes to
the input. `store` is the compressor that never copies anything.

"A compressor may limit further the ranges of values specified in the previous section and still be compliant; for example, it may
limit the range of backward pointers to some value smaller than 32K. Similarly, a compressor may limit the size of blocks so that a
compressible block fits in memory" (§3.3): `reaches` is such a limit on what may be copied, and any block may end anywhere.
-/

namespace Compression.Deflate

open Reader Format

/-! ## Elements -/

/-- What a compressor puts into a block. -/
inductive Symbol where
  | literal (b : UInt8)
  /-- "a pair <length, backward distance>" (§2). -/
  | copy (length distance : Nat)
deriving Repr, DecidableEq

/-- What a symbol adds to the output, after a text that both sides know. -/
def Symbol.piece (history out : ByteArray) : Symbol → Piece
  | literal b => .byte b
  | copy length distance =>
    if distance ≤ out.size then .copy length distance
    else .bytes (copyFrom history out 0 distance length .empty)

theorem Symbol.piece_near {history out : ByteArray} {length distance : Nat} (h : distance ≤ out.size) :
    (copy length distance).piece history out = .copy length distance := ite_eq_left h

theorem Symbol.piece_far {history out : ByteArray} {length distance : Nat} (h : ¬ distance ≤ out.size) :
    (copy length distance).piece history out = .bytes (copyFrom history out 0 distance length .empty) := ite_eq_right h

/-- The bits for a value of an alphabet with extra bits: its code, and "extra bits" that say how far it is from the first value
of the code (§3.2.5). A row of the table ends where the next one begins, so there is one code for each value: 258 is code 285, and
not code 284 with five bits of 1, whose row ends at 257. Decoders take that too (`docs/open-points.md`). -/
structure Coded (c : Code) (rows : Array (Nat × Nat)) (first value : Nat) (bits : List Bool) : Prop where
  is : ∃ i base extra code, rows[i]? = some (base, extra) ∧ base ≤ value ∧ value - base < 2 ^ extra ∧
    (∀ next ∈ rows[i + 1]?, value < next.1) ∧ c.Leads code (first + i) ∧ bits = code ++ numberBits extra (value - base)

/-- spec 062 FR3: whoever writes a value takes the same symbol for it, and the same extra bits. -/
theorem Coded.once {c : Code} {rows : Array (Nat × Nat)} {first value : Nat} {bits bits' : List Bool}
    (up : ∀ i < rows.size, ∀ j < rows.size, i < j → rows[i]!.1 < rows[j]!.1) (h : Coded c rows first value bits)
    (h' : Coded c rows first value bits') :
    ∃ s more code code', c.Leads code s ∧ c.Leads code' s ∧ bits = code ++ more ∧ bits' = code' ++ more := by
  obtain ⟨i, base, extra, code, hr, hb, he, hn, hl, rfl⟩ := h
  obtain ⟨j, base', extra', code', hr', hb', he', hn', hl', rfl⟩ := h'
  have row {i : Nat} {p : Nat × Nat} (h : rows[i]? = some p) : i < rows.size ∧ rows[i]! = p :=
    ⟨(Array.getElem?_eq_some_iff.1 h).1, by rw [getElem!_def, h]⟩
  -- A row that is not the last one with values that small ends before the next one begins.
  have below {i j : Nat} {base base' : Nat} {extra extra' : Nat} (hr : rows[i]? = some (base, extra))
      (hr' : rows[j]? = some (base', extra')) (hb' : base' ≤ value) (hn : ∀ next ∈ rows[i + 1]?, value < next.1) : ¬ i < j := fun hij => by
    have ⟨hj, ej⟩ := row hr'
    have hnext : rows[i + 1]? = some rows[i + 1]! := by
      rw [getElem!_def, Array.getElem?_eq_getElem (by omega)]
    have := hn _ (by rw [hnext]; rfl)
    rcases Nat.lt_or_eq_of_le (show i + 1 ≤ j from hij) with h | h
    · have := up _ (by omega) _ hj h
      rw [ej] at this
      dsimp only at this
      omega
    · rw [h, ej] at this
      dsimp only at this
      omega
  have : i = j := by
    have := below hr hr' hb' hn
    have := below hr' hr hb hn'
    omega
  subst this
  cases hr.symm.trans hr'
  exact ⟨_, _, _, _, hl, hl', rfl, rfl⟩

/-- The rows of both tables begin with ever larger values. -/
theorem rows_go_up : (∀ i < 29, ∀ j < 29, i < j → Gen.Deflate.lengths[i]!.1 < Gen.Deflate.lengths[j]!.1) ∧
    (∀ i < 30, ∀ j < 30, i < j → Gen.Deflate.distances[i]!.1 < Gen.Deflate.distances[j]!.1) ∧
    Gen.Deflate.lengths.size = 29 ∧ Gen.Deflate.distances.size = 30 := by decide +kernel

/-- spec 062 FR3: there is one symbol for each length and for each distance, with one value of its extra bits. -/
theorem lengths_and_distances_have_one_symbol {codes : Codes} {value : Nat} {bits bits' : List Bool} :
    (Coded codes.literals Gen.Deflate.lengths Gen.Deflate.firstLength value bits →
      Coded codes.literals Gen.Deflate.lengths Gen.Deflate.firstLength value bits' →
      ∃ s more code code', codes.literals.Leads code s ∧ codes.literals.Leads code' s ∧ bits = code ++ more ∧ bits' = code' ++ more) ∧
    (Coded codes.distances Gen.Deflate.distances 0 value bits → Coded codes.distances Gen.Deflate.distances 0 value bits' →
      ∃ s more code code', codes.distances.Leads code s ∧ codes.distances.Leads code' s ∧ bits = code ++ more ∧ bits' = code' ++ more) :=
  ⟨Coded.once (by rw [rows_go_up.2.2.1]; exact rows_go_up.1), Coded.once (by rw [rows_go_up.2.2.2]; exact rows_go_up.2.1)⟩

/-- The bits for a symbol: "encoded data blocks in the "deflate" format consist of sequences of symbols drawn from three
conceptually distinct alphabets: either literal bytes, from the alphabet of byte values (0..255), or <length, backward distance>
pairs, where the length is drawn from (3..258) and the distance is drawn from (1..32,768)" (§3.2.5). -/
inductive Encodes (codes : Codes) (reaches : (length distance : Nat) → Bool) (history out : ByteArray) :
    Symbol → List Bool → Prop where
  | literal {b code} : codes.literals.Leads code b.toNat → Encodes codes reaches history out (.literal b) code
  | copy {length distance bits bits'} :
    Coded codes.literals Gen.Deflate.lengths Gen.Deflate.firstLength length bits →
    Coded codes.distances Gen.Deflate.distances 0 distance bits' → reaches length distance = true →
    distance ≤ history.size + out.size → Encodes codes reaches history out (.copy length distance) (bits ++ bits')

/-- The bits for some symbols, one after the other, and what the output is after them. -/
inductive EncodesAll (codes : Codes) (reaches : (length distance : Nat) → Bool) (history : ByteArray) :
    (out : ByteArray) → List Symbol → List Bool → (out' : ByteArray) → Prop where
  | nil {out} : EncodesAll codes reaches history out [] [] out
  | cons {out s ss bits bits' out'} : Encodes codes reaches history out s bits →
    EncodesAll codes reaches history ((s.piece history out).add out) ss bits' out' →
    EncodesAll codes reaches history out (s :: ss) (bits ++ bits') out'

/-! ## Codes of a block (§3.2.7) -/

/-- The bits for the lengths of the code length code, in their order (§3.2.7). -/
def lengthLengthBits (lengths : List Nat) (count : Nat) : List Bool :=
  (Gen.Deflate.order.take count).flatMap fun s => numberBits Gen.Deflate.codeLengthBits (lengths.getD s 0)

/-- The bits for a sequence of code lengths, each from the ones before it, the last one first: "0 - 15: Represent code lengths of
0 - 15", "16: Copy the previous code length 3 - 6 times", "17: Repeat a code length of 0 for 3 - 10 times" and "18: Repeat a code
length of 0 for 11 - 138 times" (§3.2.7). -/
inductive LengthsBits (code : Code) : (read lengths : List Nat) → List Bool → Prop where
  | nil {read} : LengthsBits code read [] []
  | one {read length lengths bits bits'} : length ≤ Gen.Deflate.mostCodeLength → code.Leads bits length →
    LengthsBits code (length :: read) lengths bits' → LengthsBits code read (length :: lengths) (bits ++ bits')
  /-- `symbol` is 0 for the symbol that copies, and 1 or 2 for the ones that repeat a 0. -/
  | again {read lengths bits bits' symbol least extra more} : Gen.Deflate.repeats[symbol]? = some (least, extra) →
    more < 2 ^ extra → code.Leads bits (Gen.Deflate.mostCodeLength + 1 + symbol) → (symbol = 0 → read ≠ []) →
    LengthsBits code (List.replicate (least + more) (if symbol = 0 then read.headD 0 else 0) ++ read) lengths bits' →
    LengthsBits code read (List.replicate (least + more) (if symbol = 0 then read.headD 0 else 0) ++ lengths)
      (bits ++ numberBits extra more ++ bits')

/-- A repeat of the length before is read as what it repeats. -/
theorem readLengths_again (code : Code) (n left : Nat) (value : Nat) : ∀ read : List Nat, read.headD 0 = value →
    readLengths code (n + left) n read = readLengths code left 0 (List.replicate n value ++ read) := by
  induction n with
  | zero => intro read _; rw [Nat.zero_add]; rfl
  | succ n ih =>
    intro read h
    rw [show n + 1 + left = (n + left) + 1 by omega]
    show readLengths code (n + left) n (read.headD 0 :: read) = _
    rw [h, ih (value :: read) rfl, List.replicate_succ', List.append_assoc]
    rfl

theorem LengthsBits.finds {code : Code} {read lengths : List Nat} {bits : List Bool} (h : LengthsBits code read lengths bits) :
    ∀ pos, Finds (readLengths code lengths.length 0 read) pos bits (read.reverse ++ lengths) := by
  induction h with
  | nil => intro pos; rw [List.append_nil]; exact finds_pure _ _
  | @one read length lengths bits bits' hm hl _ ih =>
    intro pos
    rw [List.length_cons]
    unfold readLengths
    refine finds_bind (Code.finds_read hl pos) ?_
    dsimp only
    rw [ite_eq_left hm]
    have := ih (pos + bits.length)
    rwa [List.reverse_cons, List.append_assoc] at this
  | @again read lengths bits bits' symbol least extra more hr hm hl hs _ ih =>
    intro pos
    have some' : Gen.Deflate.repeats[symbol]! = (least, extra) := by rw [getElem!_def, hr]
    have positive : 0 < least := by
      have : ∀ s < 3, ∀ p, Gen.Deflate.repeats[s]? = some p → 0 < p.1 := by decide +kernel
      have hlt : symbol < 3 := (Array.getElem?_eq_some_iff.1 hr).1
      exact this symbol hlt _ hr
    generalize hv : (if symbol = 0 then read.headD 0 else 0) = value at ih ⊢
    rw [List.length_append, List.length_replicate,
      show least + more + lengths.length = (least + more - 1 + lengths.length) + 1 by omega]
    unfold readLengths
    rw [List.append_assoc]
    refine finds_bind (Code.finds_read hl pos) ?_
    dsimp only
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, some']
    dsimp only
    refine finds_bind (finds_number hm _) ?_
    have none : (symbol = 0 && read.isEmpty) = false := by
      by_cases h0 : symbol = 0
      · cases read with
        | nil => exact absurd rfl (hs h0)
        | cons => exact Bool.and_false _
      · simp [h0]
    rw [ite_eq_right (by rw [none]; exact Bool.false_ne_true), ite_eq_right (by omega), hv]
    have again := readLengths_again code (least + more - 1) lengths.length value (value :: read) rfl
    rw [again]
    have := ih (pos + bits.length + (numberBits extra more).length)
    rw [show List.replicate (least + more - 1) value ++ value :: read = List.replicate (least + more) value ++ read by
      rw [show least + more = least + more - 1 + 1 by omega, List.replicate_succ', List.append_assoc, Nat.add_sub_cancel]; rfl]
    rwa [List.reverse_append, List.reverse_replicate, List.append_assoc] at this

/-- What a compressor writes for the codes of a block. A code for literals and lengths leaves no bits without a symbol, for in its tree
each node has "two edges descending" (§3.2.1), and the text makes an exception for distances alone. Decoders take a single code of one
bit there too (`docs/open-points.md`). It is "5 Bits: HLIT, # of Literal/Length codes - 257 (257 - 286)", "5 Bits:
HDIST, # of Distance codes - 1 (1 - 32)", "4 Bits: HCLEN, # of Code Length codes - 4 (4 - 19)", then "(HCLEN + 4) x 3 bits: code
lengths for the code length alphabet", and the two sequences of code lengths "encoded using the code length Huffman code"
(§3.2.7). -/
structure DynamicCodes (rules : Rules) (codes : Codes) (bits : List Bool) : Prop where
  is : ∃ (literals distances lengthLengths : List Nat) (count : Nat) (code : Code) (bits₁ : List Bool),
    Gen.Deflate.HLIT.least ≤ literals.length ∧ literals.length ≤ Gen.Deflate.HLIT.most ∧
    Gen.Deflate.HDIST.least ≤ distances.length ∧ distances.length ≤ min rules.distanceCodes Gen.Deflate.HDIST.most ∧
    Gen.Deflate.HCLEN.least ≤ count ∧ count ≤ Gen.Deflate.HCLEN.most ∧
    -- A length that is not written is 0.
    lengthLengths.length = Gen.Deflate.order.length ∧ (∀ l ∈ lengthLengths, l < 2 ^ Gen.Deflate.codeLengthBits) ∧
    (∀ s ∈ Gen.Deflate.order.drop count, lengthLengths.getD s 0 = 0) ∧
    (∀ pos, Finds (codeLengthCode lengthLengths) pos [] code) ∧
    LengthsBits code [] (literals ++ distances) bits₁ ∧
    literals.getD Gen.Deflate.endOfBlock 0 ≠ 0 ∧ codeOf literals = some codes.literals ∧ codes.literals.isComplete = true ∧
    codeOf distances = some codes.distances ∧
    bits = numberBits Gen.Deflate.countBits ((literals.length - Gen.Deflate.HLIT.least) +
        2 ^ 5 * ((distances.length - Gen.Deflate.HDIST.least) + 2 ^ 5 * (count - Gen.Deflate.HCLEN.least))) ++
      lengthLengthBits lengthLengths count ++ bits₁

/-- The lengths of the code length code, as far as they are written, are put where their symbols are. -/
theorem finds_lengthLengths (lengths : List Nat) (hb : ∀ s, lengths.getD s 0 < 2 ^ Gen.Deflate.codeLengthBits) :
    ∀ (count : Nat) (order : List Nat) (read : Array Nat) (pos : Nat), count ≤ order.length →
      Finds (readCodeLengthLengths count order read) pos
        ((order.take count).flatMap fun s => numberBits Gen.Deflate.codeLengthBits (lengths.getD s 0))
        ((order.take count).foldl (fun a s => a.set! s (lengths.getD s 0)) read)
  | 0, _, _, _, _ => finds_pure _ _
  | _ + 1, [], _, _, h => absurd h (Nat.not_succ_le_zero _)
  | count + 1, s :: order, read, pos, h => by
    unfold readCodeLengthLengths
    rw [List.take_succ_cons, List.flatMap_cons, List.foldl_cons]
    exact finds_bind (finds_number (hb s) pos) (finds_lengthLengths lengths hb count order _ _ (Nat.le_of_succ_le_succ h))

/-- They are all the lengths when those that are not written are 0. -/
theorem written_lengths (lengths : List Nat) (hl : lengths.length = 19) (count : Nat)
    (h0 : ∀ s ∈ Gen.Deflate.order.drop count, lengths.getD s 0 = 0) :
    ((Gen.Deflate.order.take count).foldl (fun a s => a.set! s (lengths.getD s 0)) (Array.replicate 19 0)).toList = lengths := by
  -- What a series of writes leaves at a place.
  have get (order : List Nat) : ∀ (a : Array Nat) (k : Nat), a.size = 19 → k < 19 →
      (order.foldl (fun a s => a.set! s (lengths.getD s 0)) a)[k]? =
        if k ∈ order then some (lengths.getD k 0) else a[k]? := by
    induction order with
    | nil => intro a k _ _; simp
    | cons s order ih =>
      intro a k ha hk
      rw [List.foldl_cons, ih _ k (by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact ha) hk]
      by_cases hm : k ∈ order
      · rw [ite_eq_left hm, ite_eq_left (List.mem_cons_of_mem _ hm)]
      · rw [ite_eq_right hm, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
        by_cases hs : s = k
        · subst hs
          rw [ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (List.mem_cons_self ..)]
        · rw [ite_eq_right hs, ite_eq_right (by
            intro h
            rcases List.mem_cons.1 h with h | h
            · exact hs h.symm
            · exact hm h)]
  have size (order : List Nat) : ∀ a : Array Nat, (order.foldl (fun a s => a.set! s (lengths.getD s 0)) a).size = a.size := by
    induction order with
    | nil => intro a; rfl
    | cons s order ih => intro a; rw [List.foldl_cons, ih, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  apply List.ext_getElem?
  intro k
  rw [Array.getElem?_toList]
  by_cases hk : k < 19
  · rw [get _ _ k (Array.size_replicate) hk]
    have all : ∀ k < 19, k ∈ Gen.Deflate.order := by decide +kernel
    have there : lengths[k]? = some (lengths.getD k 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    split
    · exact there.symm
    · next hm =>
      have := all k hk
      rw [← List.take_append_drop count Gen.Deflate.order, List.mem_append] at this
      have := h0 k (this.resolve_left hm)
      rw [there, this, Array.getElem?_replicate, ite_eq_left hk]
  · rw [Array.getElem?_eq_none (by rw [size, Array.size_replicate]; omega), List.getElem?_eq_none (by omega)]

/-- What says how many codes there are is read as that. -/
theorem counts_of {l d c : Nat} (hl : l < 2 ^ 5) (hd : d < 2 ^ 5) (hc : c < 2 ^ 4) :
    l + 2 ^ 5 * (d + 2 ^ 5 * c) < 2 ^ Gen.Deflate.countBits ∧ Gen.Deflate.HLIT.of (l + 2 ^ 5 * (d + 2 ^ 5 * c)) = l + 257 ∧
      Gen.Deflate.HDIST.of (l + 2 ^ 5 * (d + 2 ^ 5 * c)) = d + 1 ∧
      Gen.Deflate.HCLEN.of (l + 2 ^ 5 * (d + 2 ^ 5 * c)) = c + 4 := by
  have h : (2 : Nat) ^ Gen.Deflate.countBits = 16384 := by decide +kernel
  refine ⟨by rw [h]; omega, ?_, ?_, ?_⟩
  · show (_ >>> 0) % (1 <<< 5) + 257 = _
    rw [Nat.shiftRight_zero, Nat.one_shiftLeft]; omega
  · show (_ >>> 5) % (1 <<< 5) + 1 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]; omega
  · show (_ >>> 10) % (1 <<< 4) + 4 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft]; omega

/-- spec 062 FR3: what the text lets a compressor write for the codes of a block is read as these codes. -/
theorem DynamicCodes.isComplete {rules : Rules} {codes : Codes} {bits : List Bool} (h : DynamicCodes rules codes bits) :
    codes.literals.isComplete = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h
  exact h

theorem DynamicCodes.describes {rules : Rules} {codes : Codes} {bits : List Bool} (h : DynamicCodes rules codes bits) :
    ∀ pos, Finds (dynamicCodes rules) pos bits codes := by
  obtain ⟨literals, distances, lengthLengths, count, code, bits₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, _, h14,
    rfl⟩ := h
  intro pos
  have d1 : Gen.Deflate.HLIT.least = 257 := rfl
  have d2 : Gen.Deflate.HLIT.most = 286 := rfl
  have d3 : Gen.Deflate.HDIST.least = 1 := rfl
  have d4 : Gen.Deflate.HDIST.most = 32 := rfl
  have d5 : Gen.Deflate.HCLEN.least = 4 := rfl
  have d6 : Gen.Deflate.HCLEN.most = 19 := rfl
  have d7 : Gen.Deflate.order.length = 19 := rfl
  rw [d1, d3, d5]
  rw [d1] at h1; rw [d2] at h2; rw [d3] at h3; rw [d4] at h4; rw [d5] at h5; rw [d6] at h6
  have ⟨c1, c2, c3, c4⟩ := counts_of (l := literals.length - 257) (d := distances.length - 1) (c := count - 4)
    (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel h1] at c2
  rw [Nat.sub_add_cancel h3] at c3
  rw [Nat.sub_add_cancel h5] at c4
  unfold dynamicCodes
  rw [List.append_assoc]
  refine finds_bind (finds_number c1 pos) ?_
  dsimp only
  rw [c2, c3, c4, ite_eq_right (by
    intro h
    rcases Bool.or_eq_true_iff.1 h with h | h
    · have := of_decide_eq_true h; omega
    · have := of_decide_eq_true h; omega)]
  have small : ∀ s, lengthLengths.getD s 0 < 2 ^ Gen.Deflate.codeLengthBits := fun s => by
    rw [List.getD_eq_getElem?_getD]
    cases hs : lengthLengths[s]? with
    | none => exact Nat.two_pow_pos _
    | some l => exact h8 l (List.mem_of_getElem? hs)
  refine finds_bind (finds_lengthLengths lengthLengths small count _ _ _ (by omega)) ?_
  rw [d7, written_lengths lengthLengths (h7.trans d7) count h9]
  rw [← List.nil_append bits₁]
  refine finds_bind (h10 _) ?_
  have := h11.finds (pos + (numberBits Gen.Deflate.countBits ((literals.length - 257) +
    2 ^ 5 * ((distances.length - 1) + 2 ^ 5 * (count - 4)))).length + (lengthLengthBits lengthLengths count).length + 0)
  rw [List.length_append, List.reverse_nil, List.nil_append] at this
  refine finds_map this ?_
  have at256 : (literals ++ distances).getD Gen.Deflate.endOfBlock 0 = literals.getD Gen.Deflate.endOfBlock 0 := by
    have : Gen.Deflate.endOfBlock = 256 := rfl
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
  rw [at256, ite_eq_right h12, List.take_left, List.drop_left, h13]
  dsimp only
  rw [h14]
  exact finds_pure _ _

/-! ## Blocks -/

/-- The three bits of a header. -/
def headerOf (last : Bool) (type : Nat) : List Bool := numberBits Gen.Deflate.headerBits (last.toNat + 2 * type)

/-- The bits of a block that begins at a position, and what the output is after it. -/
inductive Block (rules : Rules) (reaches : (length distance : Nat) → Bool) (history : ByteArray) (pos : Nat) (out : ByteArray)
    (last : Bool) : List Bool → (out' : ByteArray) → Prop where
  /-- "Any bits of input up to the next byte boundary are ignored. The rest of the block consists of the following information:"
  LEN, NLEN, and "LEN bytes of literal data" (§3.2.4). -/
  | stored {bytes : ByteArray} {fill : List Bool} : bytes.size < 2 ^ 16 →
    pos + Gen.Deflate.headerBits + fill.length = 8 * ((pos + Gen.Deflate.headerBits + 7) / 8) →
    Block rules reaches history pos out last
      (headerOf last 0 ++ fill ++ numberBits 32 (bytes.size + 2 ^ 16 * (65535 - bytes.size)) ++ bytesBits bytes) (out ++ bytes)
  /-- A block with the fixed codes (§3.2.6): symbols, and the end of the block. -/
  | fixed {symbols bits code out'} : EncodesAll fixedCodes reaches history out symbols bits out' →
    fixedCodes.literals.Leads code Gen.Deflate.endOfBlock →
    Block rules reaches history pos out last (headerOf last 1 ++ bits ++ code) out'
  /-- A block with codes of its own (§3.2.7). -/
  | dynamic {codes description symbols bits code out'} : DynamicCodes rules codes description →
    EncodesAll codes reaches history out symbols bits out' → codes.literals.Leads code Gen.Deflate.endOfBlock →
    Block rules reaches history pos out last (headerOf last 2 ++ description ++ bits ++ code) out'

/-- The bits of some blocks, none of which is the last one. -/
inductive Blocks (rules : Rules) (reaches : (length distance : Nat) → Bool) (history : ByteArray) :
    (pos : Nat) → (out : ByteArray) → List Bool → (out' : ByteArray) → Prop where
  | nil {pos out} : Blocks rules reaches history pos out [] out
  | cons {pos out bits out₁ bits' out'} : Block rules reaches history pos out false bits out₁ →
    Blocks rules reaches history (pos + bits.length) out₁ bits' out' →
    Blocks rules reaches history pos out (bits ++ bits') out'

/-- What a compressor may write for an input: some blocks and a last one, "BFINAL is set if and only if this is the last block of
the data set" (§3.2.3). "Unless otherwise indicated below, a compliant decompressor must be able to accept and decompress any data
set that conforms to all the specifications presented here; a compliant compressor must produce data sets that conform to all the
specifications presented here" (§1.4): these. -/
def Compresses (rules : Rules) (reaches : (length distance : Nat) → Bool) (history input : ByteArray) (bits : List Bool) : Prop :=
  ∃ first out last, Blocks rules reaches history 0 .empty first out ∧ Block rules reaches history first.length out true last input ∧
    bits = first ++ last

/-- The format in which copies are held to `reaches`. -/
@[inline] def formatWithin (reaches : (length distance : Nat) → Bool) (rules : Rules) (history : ByteArray) : Format State Error where
  start := .header
  next := nextWithin reaches rules history 0
  budget left _ := left

variable {rules : Rules} {reaches : (length distance : Nat) → Bool} {history : ByteArray}

/-- What is found by whoever keeps only a part of the output is found by the decoder, which takes every distance. -/
theorem finds_farther {s : State} {out : ByteArray} {pos : Nat} {bits : List Bool} {e : Next State}
    (h : Finds ((formatWithin reaches rules history).next s out) pos bits e) : Finds ((format rules history).next s out) pos bits e := by
  have mono {α : Type} {r : Reader Error α} {f g : α → Reader Error (Next State)}
      (hf : ∀ a data pos e pos', f a data pos = .ok e pos' → g a data pos = .ok e pos') (data : ByteArray) (pos : Nat) (e : Next State)
      (pos' : Nat) (h : (r >>= f) data pos = .ok e pos') : (r >>= g) data pos = .ok e pos' := by
    obtain ⟨a, mid, h1, h2⟩ := bind_ok h
    show Reader.bind r g data pos = _
    unfold Reader.bind
    rw [h1]
    exact hf _ _ _ _ _ h2
  intro data hd
  replace h := h data hd
  cases s with
  | header | stored => exact h
  | coded codes last =>
    show element (fun _ _ => true) codes last history 0 out data pos = _
    replace h : element reaches codes last history 0 out data pos = _ := h
    unfold element at h ⊢
    refine mono (fun value data pos e pos' h => ?_) _ _ _ _ h
    cases value with
    | none => exact h
    | some value =>
      dsimp only at h ⊢
      split at h
      · next hv => rw [ite_eq_left hv]; exact h
      next hv =>
      rw [ite_eq_right hv]
      split at h
      · next hv => rw [ite_eq_left hv]; exact h
      next hv =>
      rw [ite_eq_right hv]
      cases hl : lengthOf value with
      | none => rw [hl] at h; exact h
      | some row =>
        rw [hl] at h
        refine mono (fun length => mono fun code data pos e pos' h => ?_) _ _ _ _ h
        cases code with
        | none => exact h
        | some code =>
          dsimp only at h ⊢
          cases hr : distanceOf code with
          | none => rw [hr] at h; exact h
          | some row' =>
            rw [hr] at h
            refine mono (fun distance data pos e pos' h => ?_) _ _ _ _ h
            split at h
            · cases h
            · exact h

/-! ## They decode to the input -/

/-- An element of a block is read as what was meant. -/
theorem Encodes.finds {codes : Codes} {out : ByteArray} {s : Symbol} {bits : List Bool} (h : Encodes codes reaches history out s bits)
    (last : Bool) (pos : Nat) :
    Finds (element reaches codes last history 0 out) pos bits (.more (s.piece history out) (.coded codes last)) := by
  cases h with
  | @literal b code hl =>
    unfold element
    refine finds_map (Code.finds_read hl pos) ?_
    have : b.toNat < Gen.Deflate.endOfBlock := b.toNat_lt
    dsimp only
    rw [ite_eq_left this]
    show Finds (pure _) _ _ _
    have : b.toNat.toUInt8 = b := by simp
    rw [this]
    exact finds_pure _ _
  | @copy length distance bits bits' h1 h2 hr hd =>
    unfold element
    obtain ⟨i, base, extra, code, hrow, hb, he, _, hl, rfl⟩ := h1
    obtain ⟨j, base', extra', code', hrow', hb', he', _, hl', rfl⟩ := h2
    rw [List.append_assoc]
    refine finds_bind (Code.finds_read hl pos) ?_
    dsimp only
    have hi : ¬ Gen.Deflate.firstLength + i < Gen.Deflate.endOfBlock := by
      have h1 : Gen.Deflate.firstLength = 257 := rfl
      have h2 : Gen.Deflate.endOfBlock = 256 := rfl
      omega
    have hi' : ¬ Gen.Deflate.firstLength + i = Gen.Deflate.endOfBlock := by
      have h1 : Gen.Deflate.firstLength = 257 := rfl
      have h2 : Gen.Deflate.endOfBlock = 256 := rfl
      omega
    rw [ite_eq_right hi, ite_eq_right hi']
    unfold lengthOf
    rw [Nat.add_sub_cancel_left, hrow]
    dsimp only
    refine finds_bind (finds_number he _) (finds_bind (Code.finds_read hl' _) ?_)
    dsimp only
    unfold distanceOf
    rw [Nat.zero_add, hrow']
    dsimp only
    refine finds_map (finds_number he' _) ?_
    rw [Nat.add_sub_cancel' hb, Nat.add_sub_cancel' hb', hr]
    rw [ite_eq_right (by simp), Nat.sub_zero]
    by_cases h : distance ≤ out.size
    · rw [ite_eq_left h, Symbol.piece_near h]; exact finds_pure _ _
    · rw [ite_eq_right h, Symbol.piece_far h, ite_eq_left hd]; exact finds_pure _ _

theorem lawful_within (reaches : Nat → Nat → Bool) (rules : Rules) (history : ByteArray) :
    (formatWithin reaches rules history).Lawful where
  steady s out := (steady_nextWithin reaches rules history 0 s out).settled
  budget {s out data pos p s' pos'} hp h := by
    have := eager_nextWithin reaches rules history 0 s out h
    have := (steady_nextWithin reaches rules history 0 s out).inside hp h
    show 8 * data.size - pos' < 8 * data.size - pos
    omega

/-! ### What decoders take, and compressors may not write -/

/-- The codes that a block describes, when it has any. -/
def codesIn (rules : Rules) : Reader Error (Option Codes) := do
  match Gen.Deflate.BlockType.of (Gen.Deflate.BTYPE.of (← .number Gen.Deflate.headerBits)) with
  | .dynamic => return some (← dynamicCodes rules)
  | _ => return none

/-- The length that an element of a block has, when it is one, with the number of its row. -/
def lengthIn (codes : Codes) : Reader Error (Option (Nat × Nat)) := do
  let some value ← codes.literals.read | return none
  if value < Gen.Deflate.firstLength then return none
  else
    let some (base, extra) := lengthOf value | return none
    return some (value - Gen.Deflate.firstLength, base + (← .number extra))

/-- Whether the codes that a block describes leave no bits without a symbol of literals and lengths (`DynamicCodes`). -/
def codesAreComplete : Read Error (Option Codes) → Bool
  | .ok (some codes) _ => codes.literals.isComplete
  | _ => true

/-- Whether a length ends before the next row begins (`Coded`). -/
def lengthIsInRow : Read Error (Option (Nat × Nat)) → Bool
  | .ok (some (i, length)) _ => (Gen.Deflate.lengths[i + 1]?).all (length < ·.1)
  | _ => true

/-- Whether a compressor may write an element with these bits. Decoders take two things that the text does not have: a code for literals
and lengths that is a single one of one bit, and a length whose extra bits go over the end of its row. -/
def isWritable (rules : Rules) : State → (out : ByteArray) → (bits : List Bool) → Bool
  | .header, _, bits => codesAreComplete (codesIn rules (pack bits) 0)
  | .coded codes _, _, bits => lengthIsInRow (lengthIn codes (pack bits) 0)
  | .stored .., _, _ => true

/-- The streams that a compressor may write, as a format of their own: `compressed_streams_are_written`. -/
def written (reaches : (length distance : Nat) → Bool) (rules : Rules) (history : ByteArray) : Format State Error :=
  (formatWithin reaches rules history).holding (isWritable rules) .literalLengths

theorem lawful_written (reaches : Nat → Nat → Bool) (rules : Rules) (history : ByteArray) : (written reaches rules history).Lawful where
  steady s out := (steady_holding (steady_nextWithin reaches rules history 0 s out) _ _).settled
  budget hp h := (lawful_within reaches rules history).budget hp (holding_ok.1 h).1

/-- What a reader finds in the first ones of some bits. -/
theorem reads_first {α : Type} {r : Reader Error α} {a : α} {bits : List Bool} (h : Finds r 0 bits a) (more : List Bool) :
    ∃ pos, r (pack (bits ++ more)) 0 = .ok a pos := ⟨_, h _ (hasBits_append.1 (hasBits_pack _)).1⟩

theorem Encodes.isWritable {codes : Codes} {out : ByteArray} {s : Symbol} {bits : List Bool} (h : Encodes codes reaches history out s bits)
    (last : Bool) (out' : ByteArray) : isWritable rules (.coded codes last) out' bits = true := by
  show lengthIsInRow (lengthIn codes (pack bits) 0) = true
  cases h with
  | @literal b _ hl =>
    have : Finds (lengthIn codes) 0 bits none := by
      unfold lengthIn
      refine finds_map (Code.finds_read hl 0) ?_
      dsimp only
      have : b.toNat < Gen.Deflate.firstLength := Nat.lt_trans b.toNat_lt (by decide)
      rw [ite_eq_left this]
      exact finds_pure _ _
    obtain ⟨_, h⟩ := reads_first this []
    rw [List.append_nil] at h
    rw [h]
    rfl
  | @copy length distance bits bits' h1 _ _ _ =>
    obtain ⟨i, base, extra, code, hrow, hb, he, hn, hl, rfl⟩ := h1
    have : Finds (lengthIn codes) 0 (code ++ numberBits extra (length - base)) (some (i, length)) := by
      unfold lengthIn
      refine finds_bind (Code.finds_read hl 0) ?_
      dsimp only
      rw [ite_eq_right (by omega)]
      unfold lengthOf
      rw [Nat.add_sub_cancel_left, hrow]
      dsimp only
      refine finds_map (finds_number he _) ?_
      rw [Nat.add_sub_cancel' hb]
      exact finds_pure _ _
    obtain ⟨_, h⟩ := reads_first this bits'
    rw [h]
    show (Gen.Deflate.lengths[i + 1]?).all (length < ·.1) = true
    cases hr : Gen.Deflate.lengths[i + 1]? with
    | none => rfl
    | some next => exact decide_eq_true (hn next (by rw [hr]; rfl))

theorem end_isWritable {codes : Codes} {bits : List Bool} (h : codes.literals.Leads bits Gen.Deflate.endOfBlock) (last : Bool)
    (out : ByteArray) : isWritable rules (.coded codes last) out bits = true := by
  show lengthIsInRow (lengthIn codes (pack bits) 0) = true
  have : Finds (lengthIn codes) 0 bits none := by
    unfold lengthIn
    refine finds_map (Code.finds_read h 0) ?_
    dsimp only
    rw [ite_eq_left (by decide)]
    exact finds_pure _ _
  obtain ⟨_, h⟩ := reads_first this []
  rw [List.append_nil] at h
  rw [h]
  rfl

theorem EncodesAll.goes {codes : Codes} {out out' : ByteArray} {symbols : List Symbol} {bits : List Bool}
    (h : EncodesAll codes reaches history out symbols bits out') (last : Bool) : ∀ pos,
    Goes (written reaches rules history) pos out (.coded codes last) bits out' (.coded codes last) := by
  induction h with
  | nil => exact fun _ => .here
  | cons hs _ ih => exact fun pos => .step (finds_holding (hs.finds last pos) (hs.isWritable last _)) (ih _)

/-- The end of a block is read as that. -/
theorem finds_end {codes : Codes} {code : List Bool} (h : codes.literals.Leads code Gen.Deflate.endOfBlock) (last : Bool)
    (out : ByteArray) (pos : Nat) :
    Finds ((written reaches rules history).next (.coded codes last) out) pos code (endOfBlock last .nothing) := by
  refine finds_holding ?_ (end_isWritable h last out)
  show Finds (element reaches codes last history 0 out) pos code _
  unfold element
  refine finds_map (Code.finds_read h pos) ?_
  dsimp only
  rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
  exact finds_pure _ _

theorem header_of (last : Bool) (type : Nat) (h : type < 4) :
    last.toNat + 2 * type < 2 ^ Gen.Deflate.headerBits ∧ (Gen.Deflate.BFINAL.of (last.toNat + 2 * type) == 1) = last ∧
      Gen.Deflate.BTYPE.of (last.toNat + 2 * type) = type := by
  have : ∀ last : Bool, ∀ type < 4, last.toNat + 2 * type < 2 ^ Gen.Deflate.headerBits ∧
      (Gen.Deflate.BFINAL.of (last.toNat + 2 * type) == 1) = last ∧ Gen.Deflate.BTYPE.of (last.toNat + 2 * type) = type := by
    decide +kernel
  exact this last type h

/-- A block with no codes of its own may be written, and one whose code for literals and lengths is complete. -/
theorem header_isWritable (last : Bool) {type : Nat} (ht : type < 4) (bits : List Bool) (out : ByteArray)
    (h : Gen.Deflate.BlockType.of type ≠ .dynamic ∨ ∃ codes, (∀ pos, Finds (dynamicCodes rules) pos bits codes) ∧
      codes.literals.isComplete = true) : isWritable rules .header out (headerOf last type ++ bits) = true := by
  have ⟨h1, _, h3⟩ := header_of last type ht
  show codesAreComplete (codesIn rules (pack (headerOf last type ++ bits)) 0) = true
  by_cases ht : Gen.Deflate.BlockType.of type = .dynamic
  · obtain ⟨codes, hd, hc⟩ := h.resolve_left (fun h => h ht)
    have : Finds (codesIn rules) 0 (headerOf last type ++ bits) (some codes) := by
      unfold codesIn
      refine finds_bind (finds_number h1 0) ?_
      rw [h3, ht]
      exact finds_map (hd _) (finds_pure _ _)
    obtain ⟨_, h⟩ := reads_first this []
    rw [List.append_nil] at h
    rw [h]
    exact hc
  · have : Finds (codesIn rules) 0 (headerOf last type) none := by
      unfold codesIn
      refine finds_map (finds_number h1 0) ?_
      rw [h3]
      generalize Gen.Deflate.BlockType.of type = kind at ht
      cases kind with
      | dynamic => exact absurd rfl ht
      | stored | fixed | reserved => exact finds_pure _ _
    obtain ⟨_, h⟩ := reads_first this bits
    rw [h]
    rfl

/-- The lengths of a stored block are read as what they are. -/
theorem stored_lengths {n : Nat} (h : n < 2 ^ 16) :
    n + 2 ^ 16 * (65535 - n) < 2 ^ (8 * Gen.Deflate.lengthBytes) ∧ Gen.Deflate.LEN.of (n + 2 ^ 16 * (65535 - n)) = n ∧
      Gen.Deflate.NLEN.of (n + 2 ^ 16 * (65535 - n)) = 65535 - n := by
  have h1 : (2 : Nat) ^ (8 * Gen.Deflate.lengthBytes) = 2 ^ 16 * 2 ^ 16 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; omega
  · show ((n + 2 ^ 16 * (65535 - n)) >>> 0) % (1 <<< 16) = n
    rw [Nat.shiftRight_zero, Nat.one_shiftLeft]
    omega
  · show ((n + 2 ^ 16 * (65535 - n)) >>> 16) % (1 <<< 16) = 65535 - n
    rw [Nat.shiftRight_eq_div_pow, Nat.one_shiftLeft, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 16), Nat.div_eq_of_lt h, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]

/-- The bytes of a stored block are read one by one. -/
theorem goes_stored (last : Bool) : ∀ (bytes : List UInt8) (b : UInt8) (out : ByteArray) (pos : Nat),
    ∃ s : State, Goes (written reaches rules history) pos out (.stored bytes.length last)
      ((b :: bytes).dropLast.flatMap fun b => numberBits 8 b.toNat) (out ++ (b :: bytes).dropLast.toByteArray) s ∧
      ∀ out, Finds ((written reaches rules history).next s out) (pos + 8 * bytes.length)
        (numberBits 8 ((b :: bytes).getLast nofun).toNat) (endOfBlock last (.byte ((b :: bytes).getLast nofun)))
  | [], b, out, pos => by
    refine ⟨.stored 0 last, ?_, fun out => ?_⟩
    · have : out ++ ([] : List UInt8).toByteArray = out := ByteArray.append_empty
      rw [show ([b] : List UInt8).dropLast = [] from rfl, this]
      exact .here
    · refine finds_holding ?_ rfl
      show Finds (nextWithin reaches rules history 0 (.stored 0 last) out) _ _ _
      unfold nextWithin
      refine finds_map (finds_number b.toNat_lt _) ?_
      show Finds (pure _) _ _ _
      have : b.toNat.toUInt8 = b := by simp
      rw [this]
      exact finds_pure _ _
  | c :: bytes, b, out, pos => by
    obtain ⟨s, h1, h2⟩ := goes_stored last bytes c (out.push b) (pos + 8)
    refine ⟨s, ?_, fun out => ?_⟩
    · have hn : Finds ((written reaches rules history).next (.stored (bytes.length + 1) last) out) pos (numberBits 8 b.toNat)
          (.more (.byte b) (.stored bytes.length last)) := by
        refine finds_holding ?_ rfl
        show Finds (nextWithin reaches rules history 0 (.stored (bytes.length + 1) last) out) _ _ _
        unfold nextWithin
        refine finds_map (finds_number b.toNat_lt _) ?_
        show Finds (pure _) _ _ _
        have : b.toNat.toUInt8 = b := by simp
        rw [this]
        exact finds_pure _ _
      have := Goes.step hn (by rw [numberBits_length]; exact h1)
      rw [show (b :: c :: bytes).dropLast = b :: (c :: bytes).dropLast from rfl, List.flatMap_cons]
      have same : out ++ (b :: (c :: bytes).dropLast).toByteArray = out.push b ++ (c :: bytes).dropLast.toByteArray := by
        rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ← List.toByteArray_append]
        rfl
      rw [same]
      exact this
    · have := h2 out
      rw [show pos + 8 * (c :: bytes).length = pos + 8 + 8 * bytes.length by rw [List.length_cons]; omega]
      exact this

/-- How a block is read: from its header up to its last element, which `Goes` has not. -/
theorem Block.goes {pos : Nat} {out out' : ByteArray} {last : Bool} {bits : List Bool}
    (h : Block rules reaches history pos out last bits out') :
    ∃ bits₁ out₁ s bits₂ p, bits = bits₁ ++ bits₂ ∧
      Goes (written reaches rules history) pos out .header bits₁ out₁ s ∧ p.add out₁ = out' ∧
      Finds ((written reaches rules history).next s out₁) (pos + bits₁.length) bits₂ (endOfBlock last p) := by
  -- The three bits of the header say the type of the block.
  have head {type : Nat} (ht : type < 4) {bits : List Bool} {e : Next State} (h : Finds (match Gen.Deflate.BlockType.of type with
      | .stored => (do
        .align
        let lengths ← .number (8 * Gen.Deflate.lengthBytes)
        let length := Gen.Deflate.LEN.of lengths
        if length + Gen.Deflate.NLEN.of lengths ≠ 65535 then .fail .storedLengths
        else match length with
          | 0 => pure (endOfBlock last .nothing)
          | more + 1 => pure (.more .nothing (.stored more last)))
      | .fixed => pure (.more .nothing (.coded fixedCodes last))
      | .dynamic => return .more .nothing (.coded (← dynamicCodes rules) last)
      | .reserved => .fail .reservedBlockType) (pos + (headerOf last type).length) bits e)
      (hw : Gen.Deflate.BlockType.of type ≠ .dynamic ∨ ∃ codes, (∀ pos, Finds (dynamicCodes rules) pos bits codes) ∧
        codes.literals.isComplete = true) :
      Finds ((written reaches rules history).next .header out) pos (headerOf last type ++ bits) e := by
    have ⟨h1, h2, h3⟩ := header_of last type ht
    refine finds_holding ?_ (header_isWritable last ht bits out hw)
    show Finds (header rules) _ _ _
    unfold header
    refine finds_bind (finds_number h1 pos) ?_
    dsimp only
    rw [h2, h3]
    exact h
  cases h with
  | @stored bytes fill hs hf =>
    have ⟨h1, h2, h3⟩ := stored_lengths hs
    have lengths {e : Next State} (he : (match bytes.size with
        | 0 => pure (endOfBlock last .nothing)
        | more + 1 => pure (.more .nothing (.stored more last))) = (pure e : Reader Error (Next State))) :
        Finds ((written reaches rules history).next .header out) pos
          (headerOf last 0 ++ (fill ++ numberBits 32 (bytes.size + 2 ^ 16 * (65535 - bytes.size)))) e := by
      refine head (by decide) ?_ (.inl (by decide))
      show Finds (do .align; _) _ _ _
      refine finds_bind (finds_align (by rw [headerOf, numberBits_length]; exact hf)) ?_
      refine finds_map (finds_number h1 _) ?_
      dsimp only
      rw [h2, h3, ite_eq_right (by omega), he]
      exact finds_pure _ _
    have whole : bytes.data.toList.toByteArray = bytes := by
      apply ByteArray.ext
      rw [List.data_toByteArray, Array.toArray_toList]
    have size : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
    cases hb : bytes.data.toList with
    | nil =>
      rw [hb] at whole
      have empty : bytes = .empty := whole.symm
      subst empty
      refine ⟨[], out, .header, _, .nothing, (List.nil_append _).symm, .here, (ByteArray.append_empty).symm, ?_⟩
      have := lengths (e := endOfBlock last .nothing) rfl
      rw [show bytesBits .empty = [] from rfl, List.append_nil]
      rw [List.append_assoc]
      exact this
    | cons b bs =>
      rw [hb] at whole size
      -- What the bytes but the last one add, and then the last one.
      have split : bytesBits bytes = ((b :: bs).dropLast.flatMap fun b => numberBits 8 b.toNat) ++
          numberBits 8 ((b :: bs).getLast nofun).toNat := by
        unfold bytesBits
        rw [hb]
        conv => lhs; rw [← List.dropLast_concat_getLast (l := b :: bs) nofun]
        rw [List.flatMap_append, List.flatMap_singleton]
      have start := lengths (e := .more .nothing (.stored bs.length last)) (by rw [← size]; rfl)
      obtain ⟨s, h4, h5⟩ := goes_stored (rules := rules) (reaches := reaches) (history := history) last bs b out (pos +
        (headerOf last 0 ++ (fill ++ numberBits 32 (bytes.size + 2 ^ 16 * (65535 - bytes.size)))).length)
      have go := Goes.step start h4
      refine ⟨_, _, s, numberBits 8 ((b :: bs).getLast nofun).toNat, .byte ((b :: bs).getLast nofun), ?_, go, ?_, ?_⟩
      · rw [split]
        simp only [List.append_assoc]
      · show (out ++ _).push _ = _
        rw [← ByteArray.append_toByteArray_singleton, ByteArray.append_assoc, ← List.toByteArray_append,
          List.dropLast_concat_getLast, whole]
      · have := h5 (out ++ (b :: bs).dropLast.toByteArray)
        have count : ((b :: bs).dropLast.flatMap fun b => numberBits 8 b.toNat).length = 8 * bs.length := by
          have all : ∀ l : List UInt8, (l.flatMap fun b => numberBits 8 b.toNat).length = 8 * l.length := fun l => by
            induction l with
            | nil => rfl
            | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, numberBits_length, List.length_cons]; omega
          rw [all, List.length_dropLast, List.length_cons, Nat.add_sub_cancel]
        rw [List.length_append, count, ← Nat.add_assoc]
        exact this
  | @fixed symbols bits code _ hs hc =>
    refine ⟨headerOf last 1 ++ bits, out', .coded fixedCodes last, code, .nothing, rfl, ?_,
      (rfl : Piece.nothing.add out' = out'), finds_end hc last out' _⟩
    · have := head (type := 1) (by decide) (bits := []) (finds_pure _ _) (.inl (by decide))
      rw [List.append_nil] at this
      exact .step this (hs.goes last _)
  | @dynamic codes description symbols bits code _ hd hs hc =>
    refine ⟨headerOf last 2 ++ description ++ bits, out', .coded codes last, code, .nothing, rfl, ?_,
      (rfl : Piece.nothing.add out' = out'), finds_end hc last out' _⟩
    · have := head (type := 2) (by decide) (bits := description) (finds_map (hd.describes _) (finds_pure _ _))
        (.inr ⟨codes, hd.describes, hd.isComplete⟩)
      exact .step this (hs.goes last _)

/-- Blocks that are not the last one are gone through. -/
theorem Blocks.goes {pos : Nat} {out out' : ByteArray} {bits : List Bool} (h : Blocks rules reaches history pos out bits out') :
    Goes (written reaches rules history) pos out .header bits out' .header := by
  induction h with
  | nil => exact .here
  | cons hb _ ih =>
    obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hb.goes
    exact (hg.trans (.one hf)).trans ih

/-- Whatever a compressor writes is made of elements that it may write. -/
theorem Compresses.elements {input : ByteArray} {bits : List Bool} (h : Compresses rules reaches history input bits) :
    (written reaches rules history).Elements input bits := by
  obtain ⟨first, out, last, hb, hl, rfl⟩ := h
  obtain ⟨bits₁, out₁, s, bits₂, p, rfl, hg, rfl, hf⟩ := hl.goes
  refine ⟨first ++ bits₁, out₁, s, bits₂, p, hb.goes.trans (by rwa [Nat.zero_add]), ?_, rfl, by rw [List.append_assoc]⟩
  rw [List.length_append]
  exact hf

/-- spec 062 FR3: so `written` takes it, and whether some bytes are such a stream can be tried. -/
theorem compressed_streams_are_written {input : ByteArray} {bits : List Bool} (h : Compresses rules reaches history input bits) :
    (written reaches rules history).decode (pack bits) = ⟨input, (pack bits).size, .done⟩ :=
  h.elements.allows (lawful_written reaches rules history)

/-- spec 062 FR3, FR4: whatever a compressor writes for an input, with any split into blocks, any codes and any copies, decodes to
that input, and uses all of the bytes that it wrote. -/
theorem compressed_streams_decode_within {input : ByteArray} {bits : List Bool}
    (h : Compresses rules reaches history input bits) :
    (formatWithin reaches rules history).decode (pack bits) = ⟨input, (pack bits).size, .done⟩ :=
  h.elements.of_holding.allows (lawful_within reaches rules history)

/-- Whatever a compressor writes is made of elements of DEFLATE. -/
theorem Compresses.areElements {input : ByteArray} {bits : List Bool} (h : Compresses rules reaches history input bits) :
    (format rules history).Elements input bits :=
  Elements.into (F := formatWithin reaches rules history) (G := format rules history) (fun h => finds_farther h) rfl (fun _ => rfl)
    h.elements.of_holding

/-- spec 062 FR3, FR4: the same for the decoder of DEFLATE, which takes every distance that there is. -/
theorem encoded_streams_decode_to_their_input {input : ByteArray} {bits : List Bool} (h : Compresses rules reaches history input bits) :
    decode (pack bits) {} rules history = ⟨input, (pack bits).size, .done⟩ := h.areElements.allows (lawful rules history)

/-- Where a block begins matters only for where a byte ends, so whole bytes before it change nothing. -/
theorem Block.moves (n : Nat) {pos : Nat} {out out' : ByteArray} {last : Bool} {bits : List Bool} :
    Block rules reaches history (8 * n + pos) out last bits out' ↔ Block rules reaches history pos out last bits out' := by
  constructor <;> intro h <;> cases h with
  | stored hs hf => exact .stored hs (by omega)
  | fixed hs hc => exact .fixed hs hc
  | dynamic hd hs hc => exact .dynamic hd hs hc

theorem Blocks.moves (n : Nat) {pos : Nat} {out out' : ByteArray} {bits : List Bool} :
    Blocks rules reaches history (8 * n + pos) out bits out' ↔ Blocks rules reaches history pos out bits out' := by
  constructor <;> intro h
  · generalize hp : 8 * n + pos = pos' at h
    induction h generalizing pos with
    | nil => exact .nil
    | cons hb _ ih => subst hp; exact .cons ((Block.moves n).1 hb) (ih (by omega))
  · induction h with
    | nil => exact .nil
    | @cons pos _ bits _ _ _ hb _ ih => exact .cons ((Block.moves n).2 hb) (by rw [Nat.add_assoc]; exact ih)

/-! ## A compressor that only stores -/

/-- The bits of a stored block that begins where a byte does. -/
def storedBits (last : Bool) (bytes : ByteArray) : List Bool :=
  headerOf last 0 ++ List.replicate 5 false ++ numberBits 32 (bytes.size + 2 ^ 16 * (65535 - bytes.size)) ++ bytesBits bytes

/-- The bits of some blocks for an input that are all stored, each with as many bytes as one can have, "limited to 65,535 bytes"
(§2), but for the last one. -/
def storeBits : (blocks : Nat) → (input : ByteArray) → List Bool
  | 0, input => storedBits true input
  | n + 1, input => storedBits false (input.extract 0 65535) ++ storeBits n (input.extract 65535 input.size)

/-- How many blocks there are before the last one. -/
def blocksBefore (size : Nat) : Nat := (size - 1) / 65535

/-- The stream that stores an input. -/
def store (input : ByteArray) : ByteArray := pack (storeBits (blocksBefore input.size) input)

theorem storedBits_length (last : Bool) (bytes : ByteArray) : (storedBits last bytes).length = 8 * (bytes.size + 5) := by
  unfold storedBits headerOf
  simp only [List.length_append, numberBits_length, List.length_replicate, bytesBits_length]
  have : Gen.Deflate.headerBits = 3 := rfl
  omega

/-- A stored block that begins where a byte does. -/
theorem stored_block {bytes : ByteArray} (h : bytes.size < 2 ^ 16) (last : Bool) {pos : Nat} (hp : pos % 8 = 0)
    (out : ByteArray) : Block rules reaches history pos out last (storedBits last bytes) (out ++ bytes) := by
  refine .stored h ?_
  have : Gen.Deflate.headerBits = 3 := rfl
  rw [List.length_replicate]
  omega

theorem storeBits_compresses (n : Nat) : ∀ (input out : ByteArray) (pos : Nat), pos % 8 = 0 → input.size ≤ 65535 * (n + 1) →
    ∃ first mid last, Blocks rules reaches history pos out first mid ∧
      Block rules reaches history (pos + first.length) mid true last (out ++ input) ∧ storeBits n input = first ++ last := by
  induction n with
  | zero =>
    intro input out pos hp hs
    exact ⟨[], out, _, .nil, stored_block (by omega) true hp out, rfl⟩
  | succ n ih =>
    intro input out pos hp hs
    have size : (input.extract 0 65535).size ≤ 65535 := by rw [ByteArray.size_extract]; omega
    have whole : input.extract 0 65535 ++ input.extract 65535 input.size = input := by
      rw [ByteArray.extract_append_extract, Nat.zero_min]
      apply ByteArray.ext
      rw [ByteArray.data_extract, Array.extract_eq_self_of_le]
      show input.size ≤ max 65535 input.size
      omega
    obtain ⟨first, mid, last, h1, h2, h3⟩ := ih (input.extract 65535 input.size) (out ++ input.extract 0 65535)
      (pos + (storedBits false (input.extract 0 65535)).length) (by rw [storedBits_length]; omega)
      (by rw [ByteArray.size_extract]; omega)
    refine ⟨storedBits false (input.extract 0 65535) ++ first, mid, last, .cons (stored_block (by omega) false hp out) h1, ?_, ?_⟩
    · rw [List.length_append, ← Nat.add_assoc]
      rwa [ByteArray.append_assoc, whole] at h2
    · rw [storeBits, h3, List.append_assoc]

/-- spec 062 FR3: a stored stream is one that a compressor may write, whatever it may copy, for it copies nothing. -/
theorem store_compresses (input : ByteArray) :
    Compresses rules reaches history input (storeBits (blocksBefore input.size) input) := by
  obtain ⟨first, mid, last, h1, h2, h3⟩ := storeBits_compresses (rules := rules) (reaches := reaches) (history := history)
    (blocksBefore input.size) input .empty 0 rfl (by unfold blocksBefore; omega)
  rw [ByteArray.empty_append, Nat.zero_add] at h2
  exact ⟨first, mid, last, h1, h2, h3⟩

/-- spec 062 FR4: what is stored decodes to what it was. -/
theorem stored_blocks_decode_to_their_contents (input : ByteArray) :
    decode (store input) {} rules history = ⟨input, (store input).size, .done⟩ :=
  encoded_streams_decode_to_their_input (store_compresses (reaches := fun _ _ => false) input)

theorem storeBits_length (n : Nat) : ∀ input : ByteArray, (storeBits n input).length = 8 * (input.size + 5 * (n + 1)) := by
  induction n with
  | zero => intro input; exact storedBits_length true input
  | succ n ih =>
    intro input
    rw [storeBits, List.length_append, storedBits_length, ih, ByteArray.size_extract, ByteArray.size_extract]
    omega

/-- spec 062 FR3: "A simple counting argument shows that no lossless compression algorithm can compress every possible input data set. For
the format defined here, the worst case expansion is 5 bytes per 32K-byte block, i.e., a size increase of
0.015% for large data sets" (§1.1). Every input has a stream that is no larger than that: this one has 5 bytes more for each
65,535, which is half as much. -/
theorem worst_case_expansion (input : ByteArray) : (store input).size = input.size + 5 * (blocksBefore input.size + 1) ∧
    (store input).size ≤ input.size + 5 * (input.size / 2 ^ 15 + 1) := by
  have size : (store input).size = input.size + 5 * (blocksBefore input.size + 1) := by
    unfold store
    rw [pack_size, storeBits_length]
    omega
  refine ⟨size, ?_⟩
  rw [size]
  unfold blocksBefore
  have : (input.size - 1) / 65535 ≤ input.size / 2 ^ 15 := by omega
  omega

end Compression.Deflate
