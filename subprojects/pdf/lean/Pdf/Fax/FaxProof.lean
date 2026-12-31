import Pdf.Fax.Encode

/-!
# The decoder of fax undoes its encoder (ISO 32000-2, 7.4.6; ITU-T T.4 and T.6)

Proofs for `spec 070 FR5, FR22`, from the bits up to the picture:

- the words of the tables: each comes back as what it says (`at_word`, `run_word_comes_back`, `mode_comes_back`);
- what `Encode.Bits` writes is what `peek` reads (`wrote_add`, `peek_word`, `word_is_read`);
- runs of any length and of either color (`run_comes_back`, `run_encode`);
- lines by themselves (T.4, 4.1) and by the one above them (T.4, 4.2; T.6, 2.2) (`line_comes_back`, `line_encode_one`, `line_encode_two`);
- pictures of Group 3 and Group 4 (`decode_picture`, `decode_encode`, `decode_encode_group4`), element by element (`elements_come_back`);
- `BlackIs1` (`bitAt_bytesOf`, `invert_bytesOf`, `invert_invert`, `polarity`);
- and for all data, no picture has more bytes than are allowed (`decode_within_limit`).

The uncompressed mode is not in these proofs either, for the encoder never writes it.
-/

namespace Pdf.Fax.Proof

open Filter.Encode (Bits)

/-! ## 1. Bits -/

/-- The bits of some words, one word behind the other. -/
def bitsOfAll (words : List (Nat × Nat)) : List Bool := words.flatMap bitsOf

/-- That a word has no bit in front of those that it says it has. -/
def Fits (word : Nat × Nat) : Prop := word.2 < 2 ^ word.1

instance (word : Nat × Nat) : Decidable (Fits word) := inferInstanceAs (Decidable (_ < _))

@[simp] theorem length_bitsOf (word : Nat × Nat) : (bitsOf word).length = word.1 := by simp [bitsOf]

theorem getElem?_bitsOf (word : Nat × Nat) {i : Nat} (h : i < word.1) :
    (bitsOf word)[i]? = some (word.2.testBit (word.1 - 1 - i)) := by simp [bitsOf, h]

@[simp] theorem bitsOfAll_nil : bitsOfAll [] = [] := rfl

@[simp] theorem bitsOfAll_cons (word : Nat × Nat) (rest : List (Nat × Nat)) :
    bitsOfAll (word :: rest) = bitsOf word ++ bitsOfAll rest := rfl

@[simp] theorem bitsOfAll_append (a b : List (Nat × Nat)) : bitsOfAll (a ++ b) = bitsOfAll a ++ bitsOfAll b := by
  simp [bitsOfAll]

theorem bitAt_push_of_lt (data : ByteArray) (c : UInt8) {i : Nat} (h : i < 8 * data.size) :
    bitAt (data.push c) i = bitAt data i := by
  have here : i / 8 < data.size := by omega
  have there : i / 8 < (data.push c).size := by rw [ByteArray.size_push]; omega
  unfold bitAt
  rw [getElem?_pos data _ here, getElem?_pos (data.push c) _ there]
  exact congrArg (fun c : UInt8 => c.toNat.testBit (7 - i % 8)) (Array.getElem_push_lt here)

theorem bitAt_push_self (data : ByteArray) (c : UInt8) {j : Nat} (h : j < 8) :
    bitAt (data.push c) (8 * data.size + j) = c.toNat.testBit (7 - j) := by
  have at' : (8 * data.size + j) / 8 = data.size := by omega
  have rest : (8 * data.size + j) % 8 = j := by omega
  have there : data.size < (data.push c).size := by rw [ByteArray.size_push]; omega
  unfold bitAt
  rw [at', rest, getElem?_pos (data.push c) _ there]
  exact congrArg (fun c : UInt8 => c.toNat.testBit (7 - j)) Array.getElem_push_eq

/-- What a writer has written, but for how many bits still wait: `own` are the bits of its bytes and then those that wait. -/
structure Has (bits : Bits) (own : List Bool) : Prop where
  value : bits.value < 2 ^ bits.count
  length : own.length = 8 * bits.output.size + bits.count
  output : ∀ i < 8 * bits.output.size, own[i]? = some (bitAt bits.output i)
  waiting : ∀ i < bits.count, own[8 * bits.output.size + i]? = some (bits.value.testBit (bits.count - 1 - i))

/-- What a writer has written. Fewer bits than a byte has wait for the others of theirs. -/
structure Wrote (bits : Bits) (own : List Bool) : Prop extends Has bits own where
  count : bits.count < 8

theorem wrote_nothing : Wrote {} [] where
  value := by decide
  length := rfl
  output := fun _ h => absurd h (Nat.not_lt_zero _)
  waiting := fun _ h => absurd h (Nat.not_lt_zero _)
  count := by decide

theorem wrote_whole (fuel count value : Nat) (output : ByteArray) (own : List Bool) (has : Has ⟨count, value, output⟩ own)
    (enough : count ≤ fuel) : Wrote (Bits.add.whole count value output fuel) own := by
  induction fuel generalizing count value output with
  | zero => exact ⟨has, by simp [Bits.add.whole]; omega⟩
  | succ fuel ih =>
    unfold Bits.add.whole
    split
    · exact ⟨has, by assumption⟩
    · rename_i many
      obtain ⟨_, long, before, waits⟩ := has
      simp only at long before waits
      refine ih _ _ _ ⟨Nat.mod_lt _ (Nat.two_pow_pos _), ?_, ?_, ?_⟩ (by omega)
      · simp only [ByteArray.size_push]; omega
      · simp only [ByteArray.size_push]
        intro i small
        by_cases old : i < 8 * output.size
        · rw [before i old, bitAt_push_of_lt _ _ old]
        · obtain ⟨j, rfl⟩ : ∃ j, i = 8 * output.size + j := ⟨i - 8 * output.size, by omega⟩
          rw [waits j (by omega), bitAt_push_self _ _ (by omega)]
          have : (value >>> (count - 8)).toUInt8.toNat = value >>> (count - 8) % 2 ^ 8 := UInt8.toNat_ofNat'
          rw [this, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simp only [show 7 - j < 8 by omega, decide_true, Bool.true_and]
          congr 2
          omega
      · simp only [ByteArray.size_push]
        intro i small
        rw [show 8 * (output.size + 1) + i = 8 * output.size + (8 + i) by omega, waits _ (by omega), Nat.testBit_mod_two_pow]
        simp only [show count - 8 - 1 - i < count - 8 by omega, decide_true, Bool.true_and]
        congr 2
        omega

/-- What the writer adds is the bits of the word, behind those that were there. -/
theorem wrote_add {bits : Bits} {own : List Bool} (wrote : Wrote bits own) {word : Nat × Nat} (fits : Fits word) :
    Wrote (Encode.add bits word) (own ++ bitsOf word) := by
  obtain ⟨⟨small, long, before, waits⟩, _⟩ := wrote
  obtain ⟨width, code⟩ := word
  simp only [Fits] at fits
  refine wrote_whole _ _ _ _ _ ⟨?_, ?_, ?_, ?_⟩ (Nat.le_refl _)
  · simp only
    refine Nat.or_lt_two_pow ?_ (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.shiftLeft_eq, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right small (Nat.two_pow_pos _)
  · simp only [List.length_append, length_bitsOf]; omega
  · simp only
    intro i inside
    rw [List.getElem?_append_left (by omega), before i inside]
  · simp only
    intro i inside
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases old : i < bits.count
    · rw [List.getElem?_append_left (by omega), waits i old,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ width ≤ 2 ^ (bits.count + width - 1 - i)))]
      simp only [show bits.count + width - 1 - i ≥ width by omega, decide_true, Bool.true_and, Bool.or_false]
      congr 2
      omega
    · rw [List.getElem?_append_right (by omega), getElem?_bitsOf _ (by simp only; omega)]
      simp only [show ¬ bits.count + width - 1 - i ≥ width by omega, decide_false, Bool.false_and, Bool.false_or]
      congr 2
      omega

theorem wrote_all {bits : Bits} {own : List Bool} (wrote : Wrote bits own) (words : List (Nat × Nat)) (fit : ∀ word ∈ words, Fits word) :
    Wrote (words.foldl Encode.add bits) (own ++ bitsOfAll words) := by
  induction words generalizing bits own with
  | nil => simpa using wrote
  | cons word rest ih =>
    have := ih (wrote_add wrote (fit word List.mem_cons_self)) fun other is => fit other (List.mem_cons_of_mem _ is)
    simpa using this

/-- The bits of some data from a place on, all of them. -/
structure Rest (data : ByteArray) (pos : Nat) (own : List Bool) : Prop where
  length : pos + own.length = 8 * data.size
  bits : ∀ i < own.length, own[i]? = some (bitAt data (pos + i))

theorem Rest.behind {data : ByteArray} {pos : Nat} {a b : List Bool} (rest : Rest data pos (a ++ b)) : Rest data (pos + a.length) b where
  length := by have := rest.length; simp only [List.length_append] at this; omega
  bits := fun i small => by
    have := rest.bits (a.length + i) (by simp only [List.length_append]; omega)
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at this
    rw [this, Nat.add_assoc]

theorem bitsOf_zeros (count : Nat) : bitsOf (count, 0) = List.replicate count false := by
  simp [bitsOf, List.map_const']

/-- Behind the last bits there are zeros up to the end of a byte, and the data are what was written and these. -/
theorem rest_aligned {bits : Bits} {own : List Bool} (wrote : Wrote bits own) :
    ∃ count < 8, Rest (Encode.aligned 0 bits).output 0 (own ++ List.replicate count false) := by
  refine ⟨(8 - (bits.count + 0) % 8) % 8, by omega, ?_⟩
  have added := wrote_add (word := ((8 - (bits.count + 0) % 8) % 8, 0)) wrote (Nat.two_pow_pos _)
  have before := wrote.length
  have small := wrote.count
  rw [bitsOf_zeros] at added
  change Wrote (Encode.aligned 0 bits) _ at added
  have after := added.length
  have small' := added.count
  have none : (Encode.aligned 0 bits).count = 0 := by
    simp only [List.length_append, List.length_replicate] at after
    omega
  rw [none] at after
  exact ⟨by omega, fun i inside => by rw [added.output i (by omega), Nat.zero_add]⟩

/-! ## 2. Words -/

theorem testBit_of_bytes (a b c j : Nat) (hb : b < 2 ^ 8) (hc : c < 2 ^ 8) (h : j < 24) :
    (a <<< 16 ||| b <<< 8 ||| c).testBit j = if j < 8 then c.testBit j else if j < 16 then b.testBit (j - 8) else a.testBit (j - 16) := by
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have high (x i : Nat) (hx : x < 2 ^ 8) (hi : 8 ≤ i) : x.testBit i = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi))
  by_cases h8 : j < 8
  · simp [h8, show ¬ 16 ≤ j by omega, show ¬ 8 ≤ j by omega]
  · by_cases h16 : j < 16
    · simp [h8, h16, show ¬ 16 ≤ j by omega, show 8 ≤ j by omega, high c j hc (by omega)]
    · simp [h8, h16, show 16 ≤ j by omega, show 8 ≤ j by omega, high c j hc (by omega), high b (j - 8) hb (by omega)]

/-- The bits that the decoder looks at are those that stand there, the first one highest. -/
theorem testBit_peek (data : ByteArray) (pos count : Nat) (few : count ≤ 16) {j : Nat} (h : j < count) :
    (peek data pos count).testBit j = bitAt data (pos + (count - 1 - j)) := by
  unfold peek
  simp only
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_of_bytes _ _ _ _ (UInt8.toNat_lt _) (UInt8.toNat_lt _) (by omega)]
  simp only [h, decide_true, Bool.true_and]
  unfold bitAt
  split
  · rw [show (pos + (count - 1 - j)) / 8 = pos / 8 + 2 by omega]
    congr 1
    omega
  · split
    · rw [show (pos + (count - 1 - j)) / 8 = pos / 8 + 1 by omega]
      congr 1
      omega
    · rw [show (pos + (count - 1 - j)) / 8 = pos / 8 by omega]
      congr 1
      omega

theorem peek_lt (data : ByteArray) (pos count : Nat) : peek data pos count < 2 ^ count := Nat.mod_lt _ (Nat.two_pow_pos _)

/-- spec 070 FR5: the reader finds a word that the writer has written, whatever stands behind it. -/
theorem peek_word {data : ByteArray} {pos : Nat} {word : Nat × Nat} {behind : List Bool} (rest : Rest data pos (bitsOf word ++ behind))
    (fits : Fits word) {width : Nat} (least : word.1 ≤ width) (most : width ≤ 16) :
    peek data pos width >>> (width - word.1) = word.2 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight]
  by_cases inside : j < word.1
  · rw [testBit_peek _ _ _ most (by omega)]
    have := rest.bits (word.1 - 1 - j) (by simp only [List.length_append, length_bitsOf]; omega)
    rw [List.getElem?_append_left (by simp only [length_bitsOf]; omega), getElem?_bitsOf _ (by omega), Option.some.injEq] at this
    rw [show word.1 - 1 - (word.1 - 1 - j) = j by omega] at this
    rw [this]
    congr 1
    omega
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (peek_lt data pos width) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- That a table can be read with `width` bits at once: its words are no longer than that, and no word is the beginning of one that says
something else. -/
def Readable {α : Type} (width : Nat) (all : List (α × Nat × Nat)) : Prop :=
  ∀ own ∈ all, own.2.1 ≤ width ∧ Fits own.2 ∧ ∀ other ∈ all, own.2.1 ≤ other.2.1 → other.2.2 >>> (other.2.1 - own.2.1) = own.2.2 → other = own

/-- spec 070 FR5, FR22: each word of a readable table comes back as what it says, wherever it stands and whatever is behind it. -/
theorem at_word {α : Type} {width : Nat} {all : List (α × Nat × Nat)} (readable : Readable width all) (most : width ≤ 16)
    {a : α} {word : Nat × Nat} (is : (a, word) ∈ all) {data : ByteArray} {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOf word ++ behind)) : (Words.of width all).at width data pos = .ok (a, pos + word.1) := by
  obtain ⟨least, fits, _⟩ := readable _ is
  have found := peek_word rest fits least most
  have known : (all.find? fun (_, length, bits) => peek data pos width >>> (width - length) = bits) = some (a, word) := by
    cases look : all.find? fun (_, length, bits) => peek data pos width >>> (width - length) = bits with
    | none => exact absurd (by simpa using found) (List.find?_eq_none.1 look _ is)
    | some other =>
      obtain ⟨b, length, bits⟩ := other
      have there := List.mem_of_find?_eq_some look
      have same := List.find?_some look
      simp only [decide_eq_true_eq] at same
      obtain ⟨least', _, only'⟩ := readable _ there
      obtain ⟨_, _, only⟩ := readable _ is
      simp only at least least' only only' found
      congr 1
      by_cases shorter : word.1 ≤ length
      · refine only _ there shorter ?_
        simp only
        rw [← same, ← Nat.shiftRight_add, ← found]
        congr 1
        omega
      · refine (only' _ is (Nat.le_of_not_le shorter) ?_).symm
        simp only
        rw [← same, ← found, ← Nat.shiftRight_add]
        congr 1
        omega
  have room := rest.length
  simp only [List.length_append, length_bitsOf] at room
  unfold Words.at Words.of
  rw [Array.getElem?_map, Array.getElem?_range]
  simp only [peek_lt, ite_true, Option.map_some, known, Option.join_some, show pos + word.1 ≤ 8 * data.size by omega]

instance {α : Type} [DecidableEq α] (width : Nat) (all : List (α × Nat × Nat)) : Decidable (Readable width all) :=
  inferInstanceAs (Decidable (∀ own ∈ all, own.2.1 ≤ width ∧ Fits own.2 ∧ ∀ other ∈ all, own.2.1 ≤ other.2.1 → _ → _))

/-- The words of the runs of a color. -/
def own (isBlack : Bool) : List (Nat × Nat × Nat) := if isBlack then Gen.black else Gen.white

theorem readable_runs (isBlack : Bool) : Readable 13 (runWords (own isBlack)) := by
  cases isBlack <;> decide +kernel

theorem readable_modes : Readable 7 ((none, Gen.extensionOfTwo) :: Gen.modes.map fun (mode, word) => (some mode, word)) := by
  decide +kernel

/-! ## 3. Runs -/

/-- The words of a run, as the encoder writes them. -/
def runCode (isBlack : Bool) (length : Nat) : List (Nat × Nat) :=
  let long := if length < 2624 then 0 else length / 2560
  let rest := length - 2560 * long
  List.replicate long (Encode.wordOf (own isBlack) 2560)
    ++ ((if 64 ≤ rest then [Encode.wordOf (own isBlack) (rest / 64 * 64)] else []) ++ [Encode.wordOf (own isBlack) (rest % 64)])

theorem foldl_range_eq (count : Nat) (word : Nat × Nat) (bits : Bits) :
    (List.range count).foldl (fun bits _ => Encode.add bits word) bits = (List.replicate count word).foldl Encode.add bits := by
  induction count with
  | zero => rfl
  | succ count ih => rw [List.range_succ, List.foldl_append, ih, List.replicate_succ', List.foldl_append]; rfl

theorem encode_run (isBlack : Bool) (length : Nat) (bits : Bits) :
    Encode.run isBlack length bits = (runCode isBlack length).foldl Encode.add bits := by
  unfold Encode.run runCode
  simp only [foldl_range_eq, List.foldl_append]
  change _ = List.foldl _ _ _
  rw [show (if isBlack = true then Gen.black else Gen.white) = own isBlack from rfl]
  generalize (if length < 2624 then 0 else length / 2560) = long
  split <;> rfl

/-- spec 070 FR5: for each length that a word can say, the encoder's word is the one of the table: all up to 63, and the multiples of 64 up to
2560. -/
theorem wordOf_mem (isBlack : Bool) :
    (∀ length ∈ List.range 64, (length, Encode.wordOf (own isBlack) length) ∈ own isBlack ++ Gen.long)
      ∧ ∀ i ∈ List.range 40, ((i + 1) * 64, Encode.wordOf (own isBlack) ((i + 1) * 64)) ∈ own isBlack ++ Gen.long := by
  cases isBlack <;> decide +kernel

/-- Which table the decoder reads for a color. -/
def tableOf (isBlack : Bool) : Words (Option Nat) := if isBlack then blackWords else whiteWords

theorem tableOf_eq (isBlack : Bool) : tableOf isBlack = .of 13 (runWords (own isBlack)) := by
  cases isBlack
  · simp only [tableOf, own, Bool.false_eq_true, ite_false]; exact whiteWords.eq_1
  · simp only [tableOf, own, ite_true]; exact blackWords.eq_1

/-- spec 070 FR5, FR22: each word of the tables of runs, of either color, comes back as the length of its run. -/
theorem run_word_comes_back {isBlack : Bool} {length : Nat} {word : Nat × Nat} (is : (length, word) ∈ own isBlack ++ Gen.long)
    {data : ByteArray} {pos : Nat} {behind : List Bool} (rest : Rest data pos (bitsOf word ++ behind)) :
    (tableOf isBlack).at 13 data pos = .ok (some length, pos + word.1) := by
  rw [tableOf_eq]
  exact at_word (readable_runs isBlack) (by decide) (a := some length) (word := word)
    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(length, word), is, rfl⟩)) rest

theorem run_last {isBlack : Bool} {length : Nat} (small : length < 64) {data : ByteArray} {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOf (Encode.wordOf (own isBlack) length) ++ behind)) {atMost before : Nat} (few : before + length ≤ atMost)
    (fuel : Nat) (isLast : Bool) :
    run data isBlack atMost (fuel + 1) pos before isLast = .ok (some (before + length), pos + (Encode.wordOf (own isBlack) length).1) := by
  have found := run_word_comes_back ((wordOf_mem isBlack).1 length (List.mem_range.2 small)) rest
  unfold run
  change (((tableOf isBlack).at 13 data pos) >>= _) = _
  rw [found]
  simp only [bind, Except.bind]
  rw [ite_eq_right (by omega), ite_eq_left small]
  rfl

theorem run_multiple {isBlack : Bool} {i multiple : Nat} (is : (i + 1) * 64 = multiple) (most : i < 40)
    {data : ByteArray} {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOf (Encode.wordOf (own isBlack) multiple) ++ behind)) {atMost before : Nat} (few : before + multiple ≤ atMost)
    (fuel : Nat) :
    run data isBlack atMost (fuel + 1) pos before false
      = run data isBlack atMost fuel (pos + (Encode.wordOf (own isBlack) multiple).1) (before + multiple) (multiple ≠ 2560) := by
  subst is
  have found := run_word_comes_back ((wordOf_mem isBlack).2 i (List.mem_range.2 most)) rest
  rw [run]
  change (((tableOf isBlack).at 13 data pos) >>= _) = _
  rw [found]
  simp only [bind, Except.bind]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rfl

theorem run_repeated {isBlack : Bool} {data : ByteArray} {atMost multiple : Nat} (is : 2560 = multiple) (count : Nat)
    {pos before fuel : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOfAll (List.replicate count (Encode.wordOf (own isBlack) multiple)) ++ behind))
    (few : before + multiple * count ≤ atMost) :
    run data isBlack atMost (fuel + count) pos before false
      = run data isBlack atMost fuel (pos + (bitsOfAll (List.replicate count (Encode.wordOf (own isBlack) multiple))).length)
          (before + multiple * count) false := by
  induction count generalizing pos before with
  | zero => simp
  | succ count ih =>
    rw [List.replicate_succ, bitsOfAll_cons, List.append_assoc] at rest
    rw [Nat.mul_succ] at few ⊢
    have one := run_multiple (i := 39) (by omega) (by decide) rest (atMost := atMost) (before := before) (by omega) (fuel + count)
    have := ih (before := before + multiple) rest.behind (by omega)
    rw [length_bitsOf] at this
    rw [← Nat.add_assoc, one, show decide (multiple ≠ 2560) = false by simp [is], this, List.replicate_succ, bitsOfAll_cons,
      List.length_append, length_bitsOf, Nat.add_assoc, Nat.add_assoc, Nat.add_comm multiple]

/-- spec 070 FR5, FR22: a run of any length and of either color comes back from its words, wherever they stand and whatever is behind them. -/
theorem run_comes_back (isBlack : Bool) (length : Nat) {data : ByteArray} {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOfAll (runCode isBlack length) ++ behind)) {atMost fuel : Nat} (few : length ≤ atMost)
    (enough : (runCode isBlack length).length ≤ fuel) :
    run data isBlack atMost fuel pos 0 false = .ok (some length, pos + (bitsOfAll (runCode isBlack length)).length) := by
  revert rest enough
  unfold runCode
  simp only
  generalize count : (if length < 2624 then 0 else length / 2560) = long
  have fact : 2560 * long ≤ length ∧ length - 2560 * long < 2624 := by split at count <;> omega
  obtain ⟨fact, fact'⟩ := fact
  generalize size : length - 2560 * long = left at *
  intro rest enough
  rw [bitsOfAll_append, List.append_assoc] at rest
  have rest' := rest.behind
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at enough
  obtain ⟨more, rfl⟩ : ∃ more, fuel = more + 1 + (if 64 ≤ left then 1 else 0) + long := by
    refine ⟨fuel - (1 + (if 64 ≤ left then 1 else 0) + long), ?_⟩
    by_cases large : 64 ≤ left <;> simp only [large, List.length_cons, List.length_nil, ite_true, ite_false] at enough ⊢ <;> omega
  rw [run_repeated rfl long rest (by omega)]
  by_cases large : 64 ≤ left
  · simp only [large, ite_true, List.cons_append, List.nil_append, bitsOfAll_cons, bitsOfAll_nil, List.append_nil, List.append_assoc,
      bitsOfAll_append, List.length_append, length_bitsOf] at rest' ⊢
    rw [run_multiple (i := left / 64 - 1) (by omega) (by omega) rest' (by omega)]
    have last := rest'.behind
    simp only [length_bitsOf] at last
    rw [run_last (Nat.mod_lt _ (by decide)) last (by omega)]
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
    omega
  · simp only [large, ite_false, List.nil_append, bitsOfAll_cons, bitsOfAll_nil, List.append_nil,
      bitsOfAll_append, List.length_append, length_bitsOf] at rest' ⊢
    rw [run_last (Nat.mod_lt _ (by decide)) rest' (by omega)]
    simp only [Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
    omega

/-- The words of a run stand in the table of its color. -/
theorem runCode_in_table (isBlack : Bool) (length : Nat) : ∀ word ∈ runCode isBlack length, ∃ own', (own', word) ∈ own isBlack ++ Gen.long := by
  intro word is
  unfold runCode at is
  simp only at is
  generalize count : (if length < 2624 then 0 else length / 2560) = long at is
  have fact : length - 2560 * long < 2624 := by split at count <;> omega
  generalize length - 2560 * long = left at is fact
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at is
  rcases is with ⟨_, rfl⟩ | is | rfl
  · exact ⟨_, (wordOf_mem isBlack).2 39 (by decide)⟩
  · split at is
    · rw [List.mem_singleton] at is
      subst is
      have := (wordOf_mem isBlack).2 (left / 64 - 1) (List.mem_range.2 (by omega))
      rw [show left / 64 - 1 + 1 = left / 64 by omega] at this
      exact ⟨_, this⟩
    · exact absurd is List.not_mem_nil
  · exact ⟨_, (wordOf_mem isBlack).1 _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))⟩

/-- The words of a run are words that a line has. -/
theorem runCode_mem (isBlack : Bool) (length : Nat) : ∀ word ∈ runCode isBlack length, word ∈ lineWords := by
  intro word is
  obtain ⟨other, there⟩ := runCode_in_table isBlack length word is
  refine List.mem_append_left _ (List.mem_map.2 ⟨(other, word), ?_, rfl⟩)
  cases isBlack <;> simp only [own, Bool.false_eq_true, ite_true, ite_false, List.mem_append] at there ⊢ <;> rcases there with h | h <;> simp [h]

/-! ## 4. Lines -/

/-- What the changes of a line are: places in it, from the left to the right. -/
def IsLine (columns : Nat) (changes : List Nat) : Prop := changes.Pairwise (· < ·) ∧ ∀ change ∈ changes, change < columns

instance (columns : Nat) (changes : List Nat) : Decidable (IsLine columns changes) := inferInstanceAs (Decidable (_ ∧ _))

theorem lineWords_fit : ∀ word ∈ lineWords, Fits word ∧ 0 < word.1 := by decide +kernel

theorem length_le_bits (words : List (Nat × Nat)) (are : ∀ word ∈ words, word ∈ lineWords) : words.length ≤ (bitsOfAll words).length := by
  induction words with
  | nil => exact Nat.le_refl _
  | cons word rest ih =>
    have := (lineWords_fit word (are word List.mem_cons_self)).2
    have := ih fun other is => are other (List.mem_cons_of_mem _ is)
    simp only [bitsOfAll_cons, List.length_cons, List.length_append, length_bitsOf]
    omega

/-- A run in the data, with as much fuel as the decoder of a line gives it. -/
theorem run_in_line (isBlack : Bool) (length : Nat) {data : ByteArray} {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOfAll (runCode isBlack length) ++ behind)) {atMost : Nat} (few : length ≤ atMost) :
    run data isBlack atMost (8 * data.size) pos 0 false = .ok (some length, pos + (bitsOfAll (runCode isBlack length)).length) := by
  refine run_comes_back isBlack length rest few (Nat.le_trans (length_le_bits _ (runCode_mem isBlack length)) ?_)
  have := rest.length
  simp only [List.length_append] at this
  omega

theorem flipped_eq (changes : Array Nat) (place : Nat) (new : ∀ change ∈ changes, change < place) :
    flipped changes place = changes.push place := by
  unfold flipped
  rw [ite_eq_right]
  intro same
  exact Nat.lt_irrefl _ (new place (Array.mem_of_back? same))

/-- The words of a line by itself, from a place on, where a run of a color begins. -/
def oneCode (columns : Nat) : (start : Nat) → (isBlack : Bool) → List Nat → List (Nat × Nat)
  | start, isBlack, [] => runCode isBlack (columns - start)
  | start, isBlack, change :: rest => runCode isBlack (change - start) ++ oneCode columns change (!isBlack) rest

theorem one_from (columns start i : Nat) (changes : List Nat) (bits : Bits) :
    (((start :: changes).zip (changes ++ [columns])).zipIdx i).foldl
      (fun bits ((start, stop), i) => Encode.run (i % 2 = 1) (stop - start) bits) bits
      = (oneCode columns start (i % 2 = 1) changes).foldl Encode.add bits := by
  induction changes generalizing start i bits with
  | nil => simp [oneCode, encode_run]
  | cons change rest ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.zipIdx_cons, List.foldl_cons, oneCode, List.foldl_append]
    rw [ih, encode_run, show decide ((i + 1) % 2 = 1) = !decide (i % 2 = 1) by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Nat.add_mod]]

theorem encode_one (columns : Nat) (changes : List Nat) (bits : Bits) :
    Encode.one columns changes bits = (oneCode columns 0 false changes).foldl Encode.add bits := one_from columns 0 0 changes bits

theorem oneCode_mem (columns start : Nat) (isBlack : Bool) (changes : List Nat) :
    ∀ word ∈ oneCode columns start isBlack changes, word ∈ lineWords := by
  induction changes generalizing start isBlack with
  | nil => exact runCode_mem _ _
  | cons change rest ih =>
    intro word is
    rcases List.mem_append.1 is with is | is
    · exact runCode_mem _ _ _ is
    · exact ih _ _ _ is

theorem line_by_itself {data : ByteArray} {columns : Nat} (goesOn : Bool) (above : Array Nat) {behind : List Bool} (changes : List Nat)
    {pos : Nat} {a0 : Int} {i fuel : Nat} {done : Array Nat} {isBlack : Bool} (color : isBlack = decide (done.size % 2 = 1))
    (sorted : changes.Pairwise (· < ·)) (inside : ∀ change ∈ changes, a0 < change ∧ change < columns) (before : ∀ change ∈ done, (change : Int) ≤ a0)
    (least : -1 ≤ a0) (most : a0 < columns)
    (rest : Rest data pos (bitsOfAll (oneCode columns a0.toNat isBlack changes) ++ behind)) (enough : changes.length < fuel) :
    line data columns false goesOn above fuel pos a0 i done none
      = .ok (done ++ changes.toArray, pos + (bitsOfAll (oneCode columns a0.toNat isBlack changes)).length, none) := by
  induction changes generalizing pos a0 fuel done isBlack with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by simp only [List.length_nil] at enough; omega⟩
    simp only [oneCode] at rest ⊢
    have found := run_in_line _ _ rest (Nat.le_refl _)
    subst color
    rw [line]
    simp only [Bool.not_false, ite_true]
    rw [found]
    simp only [bind, Except.bind]
    rw [ite_eq_right (by omega)]
    simp [pure, Except.pure]
  | cons change changes ih =>
    obtain ⟨fuel, rfl⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by omega⟩
    simp only [oneCode, bitsOfAll_append, List.append_assoc] at rest ⊢
    have ⟨here, small⟩ := inside change List.mem_cons_self
    have found := run_in_line _ _ rest (atMost := columns - a0.toNat) (by omega)
    have ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
    subst color
    rw [line]
    simp only [Bool.not_false, ite_true]
    rw [found]
    simp only [bind, Except.bind]
    rw [show a0.toNat + (change - a0.toNat) = change by omega, ite_eq_left small, flipped_eq _ _ fun c is => by have := before c is; omega]
    rw [ih (a0 := change) (isBlack := !decide (done.size % 2 = 1))]
    · simp [Nat.add_assoc]
    · rw [Array.size_push]
      rcases Nat.mod_two_eq_zero_or_one done.size with h | h <;> simp [h, Nat.add_mod]
    · exact sorted
    · exact fun c is => ⟨by have := first c is; omega, (inside c (List.mem_cons_of_mem _ is)).2⟩
    · intro c is
      rcases Array.mem_push.1 is with is | rfl
      · have := before c is; omega
      · exact Int.le_refl _
    · omega
    · omega
    · exact rest.behind
    · simp only [List.length_cons] at enough; omega

/-! ## 5. Lines by the one above them -/

/-- Whether a change of the line above, by its number, can be `b1`: it is behind `a0`, and to the other color than that of `a0`. -/
def Takes (a0 : Int) (isBlack : Bool) (change i : Nat) : Bool := a0 < change && (i % 2 = 1) = isBlack

theorem seek_finds (above : Array Nat) (a0 : Int) (isBlack : Bool) (fuel i : Nat)
    (before : ∀ j < i, ∀ change, above[j]? = some change → Takes a0 isBlack change j = false) (enough : above.size ≤ i + fuel)
    (inside : i ≤ above.size) :
    seek above a0 isBlack fuel i ≤ above.size
      ∧ (∀ j < seek above a0 isBlack fuel i, ∀ change, above[j]? = some change → Takes a0 isBlack change j = false)
      ∧ ∀ change, above[seek above a0 isBlack fuel i]? = some change → Takes a0 isBlack change (seek above a0 isBlack fuel i) = true := by
  induction fuel generalizing i with
  | zero =>
    refine ⟨inside, before, fun change is => ?_⟩
    rw [seek, Array.getElem?_eq_none (by omega)] at is
    exact absurd is (by simp)
  | succ fuel ih =>
    rw [seek]
    split
    · rename_i none
      exact ⟨inside, before, fun change is => by rw [none] at is; exact absurd is (by simp)⟩
    · rename_i change is
      split
      · rename_i takes
        exact ⟨inside, before, fun other is' => by rw [is] at is'; cases is'; simpa [Takes] using takes⟩
      · rename_i takes
        refine ih (i + 1) (fun j small other is' => ?_) (by omega) (Array.getElem?_eq_some_iff.1 is).1
        by_cases same : j = i
        · subst same
          rw [is] at is'
          cases is'
          exact Bool.eq_false_iff.2 (by simpa [Takes] using takes)
        · exact before j (by omega) other is'

/-- The encoder looks for `b1` among all changes, and the decoder goes on from the last one. Both find the same. -/
theorem first_taken (above : List Nat) (a0 : Int) (isBlack : Bool) (columns k r : Nat)
    (before : ∀ j < r, ∀ change, above[j]? = some change → Takes a0 isBlack change (k + j) = false)
    (at' : ∀ change, above[r]? = some change → Takes a0 isBlack change (k + r) = true) :
    (((above.zipIdx k).filter fun (place, i) => a0 < place && (i % 2 = 1) = isBlack).map (·.1)).headD columns = above[r]?.getD columns := by
  induction above generalizing k r with
  | nil => simp
  | cons change rest ih =>
    rw [List.zipIdx_cons, List.filter_cons]
    cases r with
    | zero =>
      have := at' change rfl
      simp only [Takes, Nat.add_zero] at this
      rw [ite_eq_left this]
      rfl
    | succ r =>
      have := before 0 (by omega) change rfl
      simp only [Takes, Nat.add_zero] at this
      simp only [this, Bool.false_eq_true, ite_false, List.getElem?_cons_succ]
      refine ih (k + 1) r (fun j small other is => ?_) fun other is => ?_
      · rw [show k + 1 + j = k + (j + 1) by omega]
        exact before (j + 1) (by omega) other (by simpa using is)
      · rw [show k + 1 + r = k + (r + 1) by omega]
        exact at' other (by simpa using is)

/-- `b2` is the change behind `b1`, also where there is none of them. -/
theorem next_change (above : List Nat) (columns : Nat) (is : IsLine columns above) (r : Nat) :
    (above.find? (above[r]?.getD columns < ·)).getD columns = above[r + 1]?.getD columns := by
  obtain ⟨sorted, inside⟩ := is
  by_cases there : r < above.length
  · rw [List.getElem?_eq_getElem there, Option.getD_some]
    congr 1
    induction above generalizing r with
    | nil => exact absurd there (Nat.not_lt_zero _)
    | cons change rest ih =>
      have ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
      cases r with
      | zero =>
        rw [List.getElem_cons_zero, List.find?_cons, show decide (change < change) = false by simp]
        simp only [List.getElem?_cons_succ]
        cases rest with
        | nil => rfl
        | cons next rest => simp [first next List.mem_cons_self]
      | succ r =>
        have small : r < rest.length := by simpa using there
        have := first _ (List.getElem_mem small)
        rw [List.getElem_cons_succ, List.find?_cons, show decide (rest[r] < change) = false by simp; omega]
        simpa using ih r sorted (fun c is => inside c (List.mem_cons_of_mem _ is)) small
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega), Option.getD_none, List.find?_eq_none.2]
    · rfl
    · intro c is
      have := inside c is
      simp; omega

/-- Behind `b1` nothing is left out: all changes but the one before it are at `a0` or left of it. -/
theorem passed_changes (above : List Nat) (sorted : above.Pairwise (· < ·)) (a0 : Int) (isBlack : Bool) (r : Nat) (most : r ≤ above.length)
    (before : ∀ j < r, ∀ change, above[j]? = some change → Takes a0 isBlack change j = false) :
    ∀ j < r - 1, ∀ change, above[j]? = some change → (change : Int) ≤ a0 := by
  intro j small change is
  have here := before j (by omega) change is
  have there : j + 1 < above.length := by omega
  · have next := before (j + 1) (by omega) _ (List.getElem?_eq_getElem there)
    have ⟨small', same⟩ := List.getElem?_eq_some_iff.1 is
    have order := List.pairwise_iff_getElem.1 sorted j (j + 1) small' there (by omega)
    simp only [Takes, Bool.and_eq_false_iff, decide_eq_false_iff_not] at here next
    rw [same] at order
    rcases here with h | h
    · omega
    · rcases next with h' | h'
      · omega
      · exfalso
        rcases Nat.mod_two_eq_zero_or_one j with m | m <;> cases isBlack <;> simp [m, Nat.add_mod] at h h'

/-- The word of a mode. -/
def modeWord (mode : Gen.Mode) : Nat × Nat := (Gen.modes.lookup mode).getD (0, 0)

/-- The words of a line by the one above it: what `Encode.two` writes. -/
def twoCode (columns : Nat) (above : List Nat) : (fuel : Nat) → (a0 : Int) → (isBlack : Bool) → (changes : List Nat) → List (Nat × Nat)
  | 0, _, _, _ => []
  | fuel + 1, a0, isBlack, changes =>
    let (a1, a2) := (changes.headD columns, (changes.drop 1).headD columns)
    let behind := (above.zipIdx.filter fun (place, i) => a0 < place && (i % 2 = 1) = isBlack).map (·.1)
    let b1 := behind.headD columns
    let b2 := (above.find? (b1 < ·)).getD columns
    if b2 < a1 then modeWord .pass :: twoCode columns above fuel b2 isBlack changes
    else
      let distance : Int := (a1 : Int) - b1
      if -3 ≤ distance && distance ≤ 3 then
        modeWord (.vertical distance) :: if a1 < columns then twoCode columns above fuel a1 (!isBlack) (changes.drop 1) else []
      else
        modeWord .horizontal :: (runCode isBlack (a1 - a0.toNat) ++ (runCode (!isBlack) (a2 - a1)
          ++ if a2 < columns then twoCode columns above fuel a2 isBlack (changes.drop 2) else []))

theorem encode_two (columns : Nat) (above : List Nat) (fuel : Nat) (a0 : Int) (isBlack : Bool) (changes : List Nat) (bits : Bits) :
    Encode.two columns above fuel a0 isBlack changes bits = (twoCode columns above fuel a0 isBlack changes).foldl Encode.add bits := by
  induction fuel generalizing a0 isBlack changes bits with
  | zero => rfl
  | succ fuel ih =>
    unfold Encode.two twoCode
    simp only [ih, encode_run]
    split
    · rfl
    · split
      · split <;> rfl
      · simp only [List.foldl_cons, List.foldl_append]
        split <;> rfl

theorem modeWord_mem : (∀ mode ∈ [Gen.Mode.pass, .horizontal], (mode, modeWord mode) ∈ Gen.modes)
    ∧ ∀ distance ∈ ([-3, -2, -1, 0, 1, 2, 3] : List Int), (Gen.Mode.vertical distance, modeWord (.vertical distance)) ∈ Gen.modes := by
  decide +kernel

theorem vertical_mem {distance : Int} (near : -3 ≤ distance ∧ distance ≤ 3) :
    (Gen.Mode.vertical distance, modeWord (.vertical distance)) ∈ Gen.modes := by
  refine modeWord_mem.2 distance ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem mode_is_lineWord {mode : Gen.Mode} {word : Nat × Nat} (is : (mode, word) ∈ Gen.modes) : word ∈ lineWords :=
  List.mem_append_right _ (List.mem_map.2 ⟨(mode, word), is, rfl⟩)

theorem twoCode_mem (columns : Nat) (above : List Nat) (fuel : Nat) (a0 : Int) (isBlack : Bool) (changes : List Nat) :
    ∀ word ∈ twoCode columns above fuel a0 isBlack changes, word ∈ lineWords := by
  induction fuel generalizing a0 isBlack changes with
  | zero => exact fun _ is => absurd is List.not_mem_nil
  | succ fuel ih =>
    intro word is
    unfold twoCode at is
    simp only at is
    split at is
    · rcases List.mem_cons.1 is with rfl | is
      · exact mode_is_lineWord (modeWord_mem.1 .pass (by decide))
      · exact ih _ _ _ _ is
    · split at is
      · rename_i near
        rcases List.mem_cons.1 is with rfl | is
        · exact mode_is_lineWord (vertical_mem (by simpa using near))
        · split at is
          · exact ih _ _ _ _ is
          · exact absurd is List.not_mem_nil
      · rcases List.mem_cons.1 is with rfl | is
        · exact mode_is_lineWord (modeWord_mem.1 .horizontal (by decide))
        · rcases List.mem_append.1 is with is | is
          · exact runCode_mem _ _ _ is
          · rcases List.mem_append.1 is with is | is
            · exact runCode_mem _ _ _ is
            · split at is
              · exact ih _ _ _ _ is
              · exact absurd is List.not_mem_nil

/-- spec 070 FR5, FR22: each word of a mode comes back as this mode. -/
theorem mode_comes_back {mode : Gen.Mode} {word : Nat × Nat} (is : (mode, word) ∈ Gen.modes) {data : ByteArray} {pos : Nat}
    {behind : List Bool} (rest : Rest data pos (bitsOf word ++ behind)) : modeWords.at 7 data pos = .ok (some mode, pos + word.1) := by
  rw [modeWords.eq_1]
  exact at_word readable_modes (by decide) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(mode, word), is, rfl⟩)) rest

theorem line_by_the_other {data : ByteArray} {columns : Nat} (goesOn : Bool) {above : List Nat} (isAbove : IsLine columns above)
    {behind : List Bool} (own : Nat) {changes : List Nat}
    {pos : Nat} {a0 : Int} {i fuel : Nat} {done : Array Nat} {isBlack : Bool} (color : isBlack = decide (done.size % 2 = 1))
    (sorted : changes.Pairwise (· < ·)) (inside : ∀ change ∈ changes, a0 < change ∧ change < columns) (before : ∀ change ∈ done, (change : Int) ≤ a0)
    (least : -1 ≤ a0) (most : a0 < columns) (steps : (columns : Int) - a0 ≤ own)
    (passed : ∀ j < i - 1, ∀ change, above[j]? = some change → (change : Int) ≤ a0) (few : i ≤ above.length)
    (rest : Rest data pos (bitsOfAll (twoCode columns above own a0 isBlack changes) ++ behind))
    (enough : (twoCode columns above own a0 isBlack changes).length ≤ fuel) :
    line data columns true goesOn above.toArray fuel pos a0 i done none
      = .ok (done ++ changes.toArray, pos + (bitsOfAll (twoCode columns above own a0 isBlack changes)).length, none) := by
  induction own generalizing changes pos a0 i fuel done isBlack with
  | zero => omega
  | succ own ih =>
    obtain ⟨atMost, takes, takes'⟩ := seek_finds above.toArray a0 isBlack above.toArray.size (i - 1)
      (fun j small change is => by
        have := passed j small change (by simpa using is)
        simp only [Takes, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega) (by omega) (by simp; omega)
    generalize found : seek above.toArray a0 isBlack above.toArray.size (i - 1) = b1 at atMost takes takes'
    simp only [List.getElem?_toArray, List.size_toArray] at takes takes' atMost
    have b1_is := first_taken above a0 isBlack columns 0 b1 (by simpa using takes) (by simpa using takes')
    have b2_is := next_change above columns isAbove b1
    have passed' := passed_changes above isAbove.1 a0 isBlack b1 atMost takes
    have behind_a0 : a0 < (above[b1]?.getD columns : Nat) := by
      cases is : above[b1]? with
      | none => exact most
      | some change =>
        have := takes' change is
        simp only [Takes, Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.1
    have order : above[b1]?.getD columns ≤ above[b1 + 1]?.getD columns := by
      by_cases there : b1 + 1 < above.length
      · rw [List.getElem?_eq_getElem there, List.getElem?_eq_getElem (by omega)]
        exact Nat.le_of_lt (List.pairwise_iff_getElem.1 isAbove.1 _ _ _ there (by omega))
      · rw [List.getElem?_eq_none (l := above) (i := b1 + 1) (by omega)]
        cases is : above[b1]? with
        | none => exact Nat.le_refl _
        | some change => exact Nat.le_of_lt (isAbove.2 change (List.mem_of_getElem? is))
    -- The places of the next two changes, which can be the end of the line.
    have a1_is : a0 < (changes.headD columns : Nat) ∧ changes.headD columns ≤ columns := by
      cases changes with
      | nil => exact ⟨most, Nat.le_refl _⟩
      | cons change rest => have := inside change List.mem_cons_self; exact ⟨this.1, Nat.le_of_lt this.2⟩
    have no_change (is : ¬ changes.headD columns < columns) : changes = [] := by
      cases changes with
      | nil => rfl
      | cons change rest => exact absurd (inside change List.mem_cons_self).2 is
    unfold twoCode at rest enough ⊢
    simp only [b1_is, b2_is] at rest enough ⊢
    obtain ⟨fuel, rfl⟩ : ∃ more, fuel = more + 1 := by
      refine ⟨fuel - 1, ?_⟩
      have : 0 < fuel := by
        split at enough
        · rw [List.length_cons] at enough; omega
        · split at enough <;> rw [List.length_cons] at enough <;> omega
      omega
    rw [line]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, ← color, List.getElem?_toArray, List.size_toArray]
    simp only [List.size_toArray] at found
    rw [found]
    split at rest
    · -- The pass mode.
      rename_i isPass
      simp only [isPass, ite_true, bitsOfAll_cons, List.append_assoc, List.length_cons] at rest enough ⊢
      rw [mode_comes_back (modeWord_mem.1 .pass (by decide)) rest]
      simp only [bind, Except.bind]
      have next := rest.behind
      rw [length_bitsOf] at next
      rw [ite_eq_left (by omega), ih color sorted (fun c is => ⟨?_, (inside c is).2⟩) (fun c is => ?_) (by omega) (by omega) (by omega)
        (fun j small c is => ?_) atMost next (by omega)]
      · simp [Nat.add_assoc]
      · cases changes with
        | nil => exact absurd is List.not_mem_nil
        | cons first others =>
          simp only [List.headD_cons] at isPass
          rcases List.mem_cons.1 is with rfl | is
          · omega
          · have := (List.pairwise_cons.1 sorted).1 c is; omega
      · have := before c is; omega
      · have := passed' j small c is; omega
    · rename_i noPass
      simp only [noPass, ite_false] at enough ⊢
      split at rest
      · -- A vertical mode.
        rename_i near
        simp only [near, ite_true, bitsOfAll_cons, List.append_assoc, List.length_cons] at rest enough ⊢
        rw [mode_comes_back (vertical_mem (by simpa using near)) rest]
        simp only [bind, Except.bind]
        have next := rest.behind
        rw [length_bitsOf] at next
        rw [show ((above[b1]?.getD columns : Nat) : Int) + (((changes.headD columns : Nat) : Int) - (above[b1]?.getD columns : Nat))
          = (changes.headD columns : Nat) by omega, ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega), Int.toNat_natCast]
        cases changes with
        | nil =>
          simp only [List.headD_nil, Nat.lt_irrefl, ite_false, pure, Except.pure]
          simp
        | cons change changes =>
          have ⟨here, small⟩ := inside change List.mem_cons_self
          have ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
          simp only [List.headD_cons, small, ite_true, List.drop_succ_cons, List.drop_zero] at next enough ⊢
          rw [flipped_eq _ _ fun c is => by have := before c is; omega]
          rw [ih (isBlack := !isBlack) ?_ sorted (fun c is => ⟨?_, (inside c (List.mem_cons_of_mem _ is)).2⟩) (fun c is => ?_) (by omega)
            (by omega) (by omega) (fun j small c is => ?_) atMost next (by omega)]
          · simp [Nat.add_assoc]
          · rw [Array.size_push, color]
            rcases Nat.mod_two_eq_zero_or_one done.size with h | h <;> simp [h, Nat.add_mod]
          · have := first c is; omega
          · rcases Array.mem_push.1 is with is | rfl
            · have := before c is; omega
            · exact Int.le_refl _
          · have := passed' j small c is; omega
      · -- The horizontal mode.
        rename_i far
        rw [Bool.not_eq_true] at far
        simp only [far, Bool.false_eq_true, ite_false, bitsOfAll_cons, bitsOfAll_append, List.append_assoc, List.length_cons,
          List.length_append] at rest enough ⊢
        rw [mode_comes_back (modeWord_mem.1 .horizontal (by decide)) rest]
        simp only [bind, Except.bind]
        have next := rest.behind
        rw [length_bitsOf] at next
        rw [run_in_line _ _ next (by omega)]
        simp only
        rw [show a0.toNat + (changes.headD columns - a0.toNat) = changes.headD columns by omega]
        have next := next.behind
        cases changes with
        | nil =>
          simp only [List.headD_nil, List.drop_nil, Nat.lt_irrefl, ite_false] at next ⊢
          rw [run_in_line _ _ next (by omega)]
          simp only
          have right : ¬ (columns : Int) ≤ a0 := by omega
          simp [right, pure, Except.pure, Nat.add_assoc]
        | cons change changes =>
          have ⟨here, small⟩ := inside change List.mem_cons_self
          have ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
          have a2_is : change < (changes.headD columns : Nat) ∧ changes.headD columns ≤ columns := by
            cases changes with
            | nil => exact ⟨small, Nat.le_refl _⟩
            | cons other rest =>
              exact ⟨first other List.mem_cons_self, Nat.le_of_lt (inside other (List.mem_cons_of_mem _ List.mem_cons_self)).2⟩
          simp only [List.headD_cons, List.drop_succ_cons, List.drop_zero] at next enough ⊢
          rw [run_in_line _ _ next (by omega)]
          simp only
          simp only [show change + (changes.headD columns - change) = changes.headD columns by omega,
            show (change : Int) + ((changes.headD columns - change : Nat) : Int) = (changes.headD columns : Nat) by omega]
          simp only [show ¬ change = columns by omega]
          have next := next.behind
          cases changes with
          | nil =>
            simp only [List.headD_nil, Nat.lt_irrefl, ite_false, pure, Except.pure]
            simp [Nat.add_assoc]
            exact ⟨decide_eq_false (by omega), fun h => absurd (of_decide_eq_true h) (by omega)⟩
          | cons other changes =>
            have ⟨here', small'⟩ := inside other (List.mem_cons_of_mem _ List.mem_cons_self)
            have ⟨first', sorted⟩ := List.pairwise_cons.1 sorted
            simp only [List.headD_cons, small', ite_true, List.drop_succ_cons, List.drop_zero] at next enough a2_is ⊢
            rw [ih (isBlack := isBlack) ?_ sorted (fun c is => ⟨?_, (inside c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ is))).2⟩)
              (fun c is => ?_) (by omega) (by omega) (by omega) (fun j small c is => ?_) atMost next (by omega)]
            · simp [Nat.add_assoc]
              exact ⟨decide_eq_false (by omega), fun h => absurd (of_decide_eq_true h) (by omega)⟩
            · rw [Array.size_push, Array.size_push, color]
              rcases Nat.mod_two_eq_zero_or_one done.size with h | h <;> simp [h, Nat.add_mod]
            · have := first' c is; omega
            · rcases Array.mem_push.1 is with is | rfl
              · rcases Array.mem_push.1 is with is | rfl
                · have := before c is; omega
                · omega
              · exact Int.le_refl _
            · have := passed' j small c is; omega

/-! ## 6. Between lines -/

theorem zeros_up_to_one {data : ByteArray} (fuel : Nat) {pos m : Nat} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ true :: behind)) (enough : m < fuel) (count : Nat) :
    zeros data fuel pos count = count + m := by
  induction fuel generalizing pos m count with
  | zero => omega
  | succ fuel ih =>
    have room := rest.length
    simp only [List.length_append, List.length_replicate, List.length_cons] at room
    have here := rest.bits 0 (by simp; omega)
    rw [zeros]
    cases m with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at here
      simp [← here]
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at here
      rw [ite_eq_right (by simp [← here]; omega)]
      have next : Rest data (pos + [false].length) (List.replicate m false ++ true :: behind) :=
        Rest.behind (a := [false]) (by simpa [List.replicate_succ] using rest)
      have := ih next (by omega) (count + 1)
      rw [List.length_singleton] at this
      omega

theorem zeros_up_to_end {data : ByteArray} (fuel : Nat) {pos m : Nat} (rest : Rest data pos (List.replicate m false))
    (enough : m ≤ fuel) (count : Nat) :
    zeros data fuel pos count = count + m := by
  induction fuel generalizing pos m count with
  | zero => rw [zeros]; omega
  | succ fuel ih =>
    have room := rest.length
    simp only [List.length_replicate] at room
    rw [zeros]
    cases m with
    | zero => rw [ite_eq_left (by simp; omega)]; rfl
    | succ m =>
      have here := rest.bits 0 (by simp)
      simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at here
      rw [ite_eq_right (by simp [← here]; omega)]
      have next : Rest data (pos + [false].length) (List.replicate m false) :=
        Rest.behind (a := [false]) (by simpa [List.replicate_succ] using rest)
      have := ih next (by omega) (count + 1)
      rw [List.length_singleton] at this
      omega

theorem isOver_at_one {data : ByteArray} {pos m : Nat} {behind : List Bool} (rest : Rest data pos (List.replicate m false ++ true :: behind)) :
    isOver data pos = false := by
  have room := rest.length
  simp only [List.length_append, List.length_replicate, List.length_cons] at room
  rw [isOver, zeros_up_to_one _ rest (by omega)]
  simp; omega

theorem isOver_at_end {data : ByteArray} {pos m : Nat} (rest : Rest data pos (List.replicate m false)) : isOver data pos = true := by
  have room := rest.length
  simp only [List.length_replicate] at room
  rw [isOver, zeros_up_to_end _ rest (by omega)]
  simp; omega

theorem no_end_at_end {data : ByteArray} {pos m : Nat} (rest : Rest data pos (List.replicate m false)) (canFill : Bool) :
    endOfLine? data canFill pos = none := by
  have room := rest.length
  simp only [List.length_replicate] at room
  simp only [endOfLine?]
  rw [zeros_up_to_end _ rest (by omega), ite_eq_right (by simp; omega)]

theorem no_end_at_few {data : ByteArray} {pos m : Nat} {behind : List Bool} (rest : Rest data pos (List.replicate m false ++ true :: behind))
    (few : m < 11) (canFill : Bool) : endOfLine? data canFill pos = none := by
  have room := rest.length
  simp only [List.length_append, List.length_replicate, List.length_cons] at room
  simp only [endOfLine?]
  rw [zeros_up_to_one _ rest (by omega), ite_eq_right (by simp [Gen.endOfLine]; omega)]

theorem end_is_found {data : ByteArray} {pos m : Nat} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ (bitsOf Gen.endOfLine ++ behind))) (canFill : Bool) (can : m ≠ 0 → canFill = true) :
    endOfLine? data canFill pos = some (pos + m + 12) := by
  have same : List.replicate m false ++ (bitsOf Gen.endOfLine ++ behind) = List.replicate (m + 11) false ++ true :: behind := by
    rw [show bitsOf Gen.endOfLine = List.replicate 11 false ++ [true] by decide, ← List.replicate_append_replicate]
    simp
  rw [same] at rest
  have room := rest.length
  simp only [List.length_append, List.length_replicate, List.length_cons] at room
  simp only [endOfLine?]
  rw [zeros_up_to_one _ rest (by omega), ite_eq_left ?_]
  · congr 1
    omega
  · simp only [Gen.endOfLine, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨?_, by omega⟩
    by_cases none : m = 0
    · exact .inl (decide_eq_true (by omega))
    · exact .inr ⟨can none, decide_eq_true (by omega)⟩

theorem lineWords_begin : ∀ word ∈ lineWords, ∃ m ∈ List.range 8, bitsOf word = List.replicate m false ++ true :: (bitsOf word).drop (m + 1) := by
  decide +kernel

/-- A line begins with at most seven zeros. -/
theorem code_begins {words : List (Nat × Nat)} (some : words ≠ []) (are : ∀ word ∈ words, word ∈ lineWords) :
    ∃ m < 8, ∃ behind, bitsOfAll words = List.replicate m false ++ true :: behind := by
  cases words with
  | nil => exact absurd rfl some
  | cons word rest =>
    obtain ⟨m, small, is⟩ := lineWords_begin word (are word List.mem_cons_self)
    refine ⟨m, List.mem_range.1 small, (bitsOf word).drop (m + 1) ++ bitsOfAll rest, ?_⟩
    rw [bitsOfAll_cons]
    conv => lhs; rw [is]
    simp

/-! ## 7. What stands between and behind lines -/

/-- The words of a line behind another one, by itself or not. -/
def lineCode (columns : Nat) (isOne : Bool) (above changes : List Nat) : List (Nat × Nat) :=
  if isOne then oneCode columns 0 false changes else twoCode columns above (2 * columns + 2) (-1) false changes

theorem lineCode_mem (columns : Nat) (isOne : Bool) (above changes : List Nat) : ∀ word ∈ lineCode columns isOne above changes, word ∈ lineWords := by
  unfold lineCode
  split
  · exact oneCode_mem _ _ _ _
  · exact twoCode_mem _ _ _ _ _ _

theorem runCode_ne (isBlack : Bool) (length : Nat) : runCode isBlack length ≠ [] := by simp [runCode]

theorem lineCode_ne (columns : Nat) (isOne : Bool) (above changes : List Nat) : lineCode columns isOne above changes ≠ [] := by
  unfold lineCode
  split
  · cases changes <;> simp [oneCode, runCode_ne]
  · unfold twoCode
    simp only
    split
    · simp
    · split <;> simp

theorem oneCode_length (columns start : Nat) (isBlack : Bool) (changes : List Nat) :
    changes.length < (oneCode columns start isBlack changes).length := by
  induction changes generalizing start isBlack with
  | nil => exact List.length_pos_iff.2 (runCode_ne _ _)
  | cons change rest ih =>
    have := ih change (!isBlack)
    have := List.length_pos_iff.2 (runCode_ne isBlack (change - start))
    simp only [oneCode, List.length_append, List.length_cons]
    omega

/-- spec 070 FR5, FR22: a line comes back from its words, whether it is coded by itself or by any line above it, wherever its words stand and
whatever is behind them. -/
theorem line_comes_back {data : ByteArray} {columns : Nat} (some : 0 < columns) (goesOn isOne : Bool) {above changes : List Nat}
    (isAbove : IsLine columns above) (is : IsLine columns changes) {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOfAll (lineCode columns isOne above changes) ++ behind)) :
    line data columns (!isOne) goesOn above.toArray (16 * data.size + 16) pos (-1) 0 #[] none
      = .ok (changes.toArray, pos + (bitsOfAll (lineCode columns isOne above changes)).length, none) := by
  have room := rest.length
  have long := length_le_bits _ (lineCode_mem columns isOne above changes)
  rw [List.length_append] at room
  have inside : ∀ change ∈ changes, (-1 : Int) < change ∧ change < columns := fun c there => ⟨by omega, is.2 c there⟩
  cases isOne with
  | true =>
    simp only [lineCode, ite_true] at rest long room ⊢
    have := oneCode_length columns 0 false changes
    have := line_by_itself goesOn above.toArray changes (i := 0) (done := #[]) (a0 := -1) (isBlack := false) (fuel := 16 * data.size + 16) (by simp)
      is.1 inside (by simp) (by omega) (by omega) rest (by omega)
    simpa using this
  | false =>
    simp only [lineCode, Bool.false_eq_true, ite_false] at rest long room ⊢
    have := line_by_the_other goesOn isAbove (2 * columns + 2) (changes := changes) (i := 0) (done := #[]) (a0 := -1) (isBlack := false)
      (fuel := 16 * data.size + 16) (by simp) is.1 inside (by simp) (by omega) (by omega) (by omega) (by simp) (by omega) rest (by omega)
    simpa using this

/-- What stands right in front of a line: its end of a line, if there has to be one, and the bit for its way of coding, if there are both. -/
def front (p : Parameters) (isOne : Bool) : List Bool :=
  (if p.endOfLine then bitsOf Gen.endOfLine else []) ++ if 0 < p.k then [isOne] else []

/-- What stands behind the last line. -/
def Closes (p : Parameters) (bits : List Bool) : Prop :=
  ∃ m < 8, bits = (if p.endOfBlock then (List.replicate p.last (bitsOf Gen.endOfLine ++ if 0 < p.k then [true] else [])).flatten else [])
    ++ List.replicate m false

/-- How many zeros can stand in front of a line, or of its end of a line, which begins at a place. Where lines begin with new bytes and have no
ends, they are those up to the next byte. Otherwise they fill the time before an end of a line, and in T.6 they do so only for whole bytes. -/
def Fills (p : Parameters) (pos count : Nat) : Prop :=
  if p.isByteAligned = true ∧ p.endOfLine = false then count = (8 - pos % 8) % 8
  else count ≠ 0 → p.endOfLine = true ∧ (0 ≤ p.k ∨ p.isByteAligned = true)

/-- The bits of a picture from a line on, which begin at a place. -/
def Shape (p : Parameters) : (lines : List (List Nat)) → (above : List Nat) → (pos : Nat) → (bits : List Bool) → Prop
  | [], _, _, bits => Closes p bits
  | changes :: lines, above, pos, bits => ∃ m isOne behind,
    bits = List.replicate m false ++ (front p isOne ++ (bitsOfAll (lineCode p.columns isOne above changes) ++ behind))
      ∧ Fills p pos m ∧ (p.k = 0 → isOne = true) ∧ (p.k < 0 → isOne = false)
      ∧ Shape p lines changes (pos + (m + ((front p isOne).length + (bitsOfAll (lineCode p.columns isOne above changes)).length))) behind

/-! ## 8. Lines that begin with new bytes, without ends of lines -/

/-- Words that can be the only one of a line: that of a white run up to 63, or of a mode. -/
def singles : List (Nat × Nat) := (Gen.white.filter (·.1 < 64)).map (·.2) ++ Gen.modes.map (·.2)

theorem white_singles : ∀ length ∈ List.range 64, Encode.wordOf (own false) length ∈ singles := by decide +kernel

theorem twoCode_head (columns : Nat) (above : List Nat) (fuel : Nat) (a0 : Int) (isBlack : Bool) (changes : List Nat) :
    ∃ mode word rest, twoCode columns above (fuel + 1) a0 isBlack changes = word :: rest ∧ (mode, word) ∈ Gen.modes := by
  unfold twoCode
  simp only
  split
  · exact ⟨_, _, _, rfl, modeWord_mem.1 .pass (by decide)⟩
  · split
    · rename_i near
      exact ⟨_, _, _, rfl, vertical_mem (by simpa using near)⟩
    · exact ⟨_, _, _, rfl, modeWord_mem.1 .horizontal (by decide)⟩

/-- With which word a line begins, and which it can be when it is the only one. -/
theorem lineCode_head (columns : Nat) (isOne : Bool) (above changes : List Nat) :
    ∃ word rest, lineCode columns isOne above changes = word :: rest ∧ (rest = [] → word ∈ singles)
      ∧ if isOne then ∃ length, (length, word) ∈ own false ++ Gen.long else ∃ mode, (mode, word) ∈ Gen.modes := by
  cases isOne with
  | false =>
    obtain ⟨mode, word, rest, is, there⟩ := twoCode_head columns above (2 * columns + 1) (-1) false changes
    exact ⟨word, rest, is, fun _ => List.mem_append_right _ (List.mem_map.2 ⟨_, there, rfl⟩), mode, there⟩
  | true =>
    simp only [lineCode, ite_true]
    cases changes with
    | nil =>
      simp only [oneCode]
      have all := runCode_in_table false (columns - 0)
      cases is : runCode false (columns - 0) with
      | nil => exact absurd is (runCode_ne _ _)
      | cons word rest =>
        rw [is] at all
        refine ⟨word, rest, rfl, fun none => ?_, all word List.mem_cons_self⟩
        subst none
        have last : (runCode false (columns - 0)).getLast? = some word := by rw [is]; rfl
        unfold runCode at last
        simp only [← List.append_assoc, List.getLast?_concat, Option.some.injEq] at last
        rw [← last]
        exact white_singles _ (List.mem_range.2 (Nat.mod_lt _ (by decide)))
    | cons change changes =>
      simp only [oneCode]
      have all := runCode_in_table false (change - 0)
      cases is : runCode false (change - 0) with
      | nil => exact absurd is (runCode_ne _ _)
      | cons word rest =>
        rw [is] at all
        refine ⟨word, rest ++ oneCode columns change (!false) changes, rfl, fun none => ?_, all word List.mem_cons_self⟩
        have := oneCode_length columns change (!false) changes
        rw [(List.append_eq_nil_iff.1 none).2] at this
        exact absurd this (Nat.not_lt_zero _)

/-- What stands behind the first 1 of a word that has at least four zeros before it: another 1, or some zeros, at least one. If the word is
the only one of a line that begins with a byte, these and the ones that fill its last byte are at most three. -/
theorem behind_first_one : ∀ word ∈ lineWords, ∃ z ∈ List.range 8, bitsOf word = List.replicate z false ++ true :: (bitsOf word).drop (z + 1)
    ∧ (z < 4 ∨ (∃ r ∈ List.range 11, (bitsOf word).drop (z + 1) = List.replicate r false ++ true :: (bitsOf word).drop (z + r + 2))
      ∨ ∃ r ∈ List.range 4, r ≠ 0 ∧ (bitsOf word).drop (z + 1) = List.replicate r false
        ∧ (singles.contains word = false ∨ r + (8 - word.1 % 8) % 8 ≤ 3)) := by
  decide +kernel

theorem no_exact_end {data : ByteArray} {pos m : Nat} {behind : List Bool} (rest : Rest data pos (List.replicate m false ++ true :: behind))
    (other : m ≠ 11) : endOfLine? data false pos = none := by
  have room := rest.length
  simp only [List.length_append, List.length_replicate, List.length_cons] at room
  simp only [endOfLine?]
  rw [zeros_up_to_one _ rest (by omega), ite_eq_right (by simp [Gen.endOfLine]; omega)]

/-! ## 9. Pictures as the decoder reads them -/

theorem last_pos (p : Parameters) : ∃ n, p.last = n + 2 := by
  unfold Parameters.last
  split
  · exact ⟨0, rfl⟩
  · exact ⟨4, rfl⟩

/-- Where no end of a line stands, there is none. -/
theorem no_ends {data : ByteArray} {p : Parameters} {hasEnds isFirst : Bool} {pos m : Nat} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ true :: behind)) (few : m < 11) (fuel : Nat) : ends data p hasEnds fuel pos isFirst = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [ends, no_end_at_few rest few]

theorem no_ends_at_end {data : ByteArray} {p : Parameters} {hasEnds isFirst : Bool} {pos m : Nat} (rest : Rest data pos (List.replicate m false))
    (fuel : Nat) : ends data p hasEnds fuel pos isFirst = [] := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [ends, no_end_at_end rest]

/-- Where both ways of coding are used, a place where an end of a line begins cannot begin a line. -/
theorem not_canBegin_of_end {data : ByteArray} {p : Parameters} (both : 0 < p.k) {pos : Nat} {behind : List Bool}
    (rest : Rest data pos (bitsOf Gen.endOfLine ++ behind)) : canBegin data p pos = false := by
  have bits : bitsOf Gen.endOfLine = false :: (List.replicate 10 false ++ [true]) := by decide
  rw [bits, List.cons_append] at rest
  have first := rest.bits 0 (by simp)
  simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at first
  have seven : peek data (pos + 1) 7 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 7
    · rw [testBit_peek _ _ _ (by decide) hj, Nat.zero_testBit]
      have b := rest.bits (1 + (7 - 1 - j)) (by simp; omega)
      have repl : (false :: (List.replicate 10 false ++ [true] ++ behind))[1 + (7 - 1 - j)]? = some false := by
        rw [show 1 + (7 - 1 - j) = (7 - 1 - j) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
          List.getElem?_replicate, ite_eq_left (by omega)]
      rw [repl, Option.some.injEq] at b
      rw [show pos + 1 + (7 - 1 - j) = pos + (1 + (7 - 1 - j)) by omega, ← b]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (peek_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_testBit]
  have noMode : (modeWords[0]?).join = none := by decide +kernel
  unfold canBegin
  simp only [show ¬ p.k < 0 by omega, show ¬ p.k = 0 by omega, ite_false, ← first, Bool.false_eq_true]
  rw [Words.at, seven, noMode]

/-- `count` consecutive ends of lines (with tag 1 for `0 < p.k`) satisfy `areEnds data p count pos = true`. -/
theorem areEnds_of_closes {data : ByteArray} {p : Parameters} (both : 0 < p.k) (count pos : Nat) {behind : List Bool}
    (rest : Rest data pos ((List.replicate count (bitsOf Gen.endOfLine ++ [true])).flatten ++ behind)) :
    areEnds data p count pos = true := by
  induction count generalizing pos with
  | zero => rfl
  | succ count ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at rest
    rw [areEnds, end_is_found (m := 0) (by simpa using rest) false (by simp)]
    simp only [both, ite_true, Nat.add_zero]
    have next := rest.behind.behind
    simp only [length_bitsOf, List.length_singleton, show Gen.endOfLine.1 = 12 from rfl] at next
    exact ih (pos + 12 + 1) next

/-- `count` consecutive ends of lines followed only by trailing zeros fail `areEnds data p (count + 1) pos`. -/
theorem areEnds_false_at_eof {data : ByteArray} {p : Parameters} (both : 0 < p.k) (count m pos : Nat)
    (rest : Rest data pos ((List.replicate count (bitsOf Gen.endOfLine ++ [true])).flatten ++ List.replicate m false)) :
    areEnds data p (count + 1) pos = false := by
  induction count generalizing pos with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, List.nil_append] at rest
    rw [areEnds, no_end_at_end rest]
  | succ count ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc, List.append_assoc] at rest
    rw [areEnds, end_is_found (m := 0) (by simpa using rest) false (by simp)]
    simp only [both, ite_true, Nat.add_zero]
    have next := rest.behind.behind
    simp only [length_bitsOf, List.length_singleton, show Gen.endOfLine.1 = 12 from rfl] at next
    exact ih (pos + 12 + 1) next

/-- An end of a line, with the bit behind it, if there is one. Where lines begin with new bytes, it is one only if the data have ends of lines,
if another one is right behind it (where only one way of coding is used), or if another end follows without starting a picture end or a line. -/
theorem end_and_more {data : ByteArray} {p : Parameters} {hasEnds isFirst isOne : Bool} {pos m : Nat} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ ((bitsOf Gen.endOfLine ++ if 0 < p.k then [isOne] else []) ++ behind)))
    (can : m ≠ 0 → (p.isByteAligned || isFirst && 0 ≤ p.k) = true)
    (known : isFirst = true → p.isByteAligned = true → hasEnds = true
      ∨ p.k ≤ 0 ∧ areEnds data p 1 (pos + m + (12 + if 0 < p.k then 1 else 0)) = true
      ∨ 0 < p.k ∧ areEnds data p 1 (pos + m + (12 + if 0 < p.k then 1 else 0)) = true
        ∧ areEnds data p p.last (pos + m + (12 + if 0 < p.k then 1 else 0)) = false
        ∧ canBegin data p (pos + m + (12 + if 0 < p.k then 1 else 0)) = false)
    (zero : p.k = 0 → isOne = true) (below : p.k < 0 → isOne = false) (fuel : Nat) :
    ends data p hasEnds (fuel + 1) pos isFirst
      = (pos + m + (12 + if 0 < p.k then 1 else 0), !isOne) :: ends data p hasEnds fuel (pos + m + (12 + if 0 < p.k then 1 else 0)) false := by
  rw [List.append_assoc] at rest
  have found := end_is_found rest _ can
  have tag := rest.behind.behind
  rw [ends, found]
  simp only [List.length_replicate, length_bitsOf, show Gen.endOfLine.1 = 12 from rfl] at tag
  have word : (isFirst && p.isByteAligned && !hasEnds && canBegin data p (wholeBytes pos)
      && (!areEnds data p 1 (pos + m + (12 + if 0 < p.k then 1 else 0))
        || decide (0 < p.k) && (areEnds data p p.last (pos + m + (12 + if 0 < p.k then 1 else 0))
          || canBegin data p (pos + m + (12 + if 0 < p.k then 1 else 0))))) = false := by
    cases first : isFirst with
    | false => simp
    | true =>
      cases aligned : p.isByteAligned with
      | false => simp
      | true =>
        rcases known first aligned with h | ⟨zero, h⟩ | ⟨both, hasOne, notLast, notBegin⟩
        · simp [h]
        · simp only [show ¬ 0 < p.k by omega, ite_false, decide_false, Bool.false_and, Bool.or_false] at h ⊢
          simp [h]
        · simp [hasOne, notLast, notBegin]
  by_cases both : 0 < p.k
  · simp only [both, ite_true, List.singleton_append, decide_true, Bool.true_and] at tag word ⊢
    have room := tag.length
    have bit := tag.bits 0 (by simp)
    simp only [List.length_cons] at room
    simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at bit
    rw [← Nat.add_assoc] at word ⊢
    simp only [decide_true, show pos + m + 12 < 8 * data.size by omega, word, Bool.false_eq_true, ite_false, ite_true, ← bit]
  · have : decide (p.k < 0) = !isOne := by
      by_cases k : p.k = 0
      · simp [zero k, k]
      · have : p.k < 0 := by omega
        simp [below this, this]
    simp only [both, ite_false, Nat.add_zero, decide_false, Bool.false_and, Bool.or_false] at word
    simp only [both, decide_false, Bool.false_and, Bool.or_false, Bool.false_eq_true, ite_false, word, this, Nat.add_zero]

theorem ends_that_close {data : ByteArray} {p : Parameters} {hasEnds : Bool} {behind : List Bool} (count : Nat) {pos : Nat} {isFirst : Bool}
    (known : isFirst = true → p.isByteAligned = true → hasEnds = true ∨ p.k ≤ 0 ∧ count ≠ 0
      ∨ 0 < p.k ∧ count + 1 = p.last ∧ ∃ m, behind = List.replicate m false)
    (rest : Rest data pos ((List.replicate (count + 1) (bitsOf Gen.endOfLine ++ if 0 < p.k then [true] else [])).flatten ++ behind)) :
    ∃ last, ends data p hasEnds (count + 1) pos isFirst = last ∧ last.length = count + 1
      ∧ last.getLast?.map (·.1) = some
        (pos + (List.replicate (count + 1) (bitsOf Gen.endOfLine ++ if 0 < p.k then [true] else [])).flatten.length) := by
  have same : (if 0 < p.k then [true] else []) = if 0 < p.k then [decide (0 ≤ p.k)] else [] := by
    split
    · simp; omega
    · rfl
  rw [same] at rest ⊢
  have size : (bitsOf Gen.endOfLine ++ if 0 < p.k then [decide (0 ≤ p.k)] else []).length = 12 + if 0 < p.k then 1 else 0 := by
    rw [List.length_append, length_bitsOf]
    split <;> rfl
  generalize what : (bitsOf Gen.endOfLine ++ if 0 < p.k then [decide (0 ≤ p.k)] else []) = own at rest size ⊢
  induction count generalizing pos isFirst with
  | zero =>
    simp only [Nat.zero_add, List.replicate_one, List.flatten_singleton] at rest ⊢
    rw [← what] at rest
    have := end_and_more (m := 0) (hasEnds := hasEnds) (isFirst := isFirst) (by simpa using rest) (by simp)
      (fun first aligned => by
        rcases known first aligned with h | ⟨z, h⟩ | ⟨_, isLast, _⟩
        · exact .inl h
        · exact absurd rfl h
        · have ⟨n, hn⟩ := last_pos p; omega) (by simp +contextual) (by simp) 0
    refine ⟨_, this, ?_⟩
    simp [ends, size]
  | succ count ih =>
    rw [List.replicate_succ, List.flatten_cons, List.append_assoc] at rest
    have next := ih (isFirst := false) (by simp) rest.behind
    have another := rest.behind
    rw [← what] at rest
    rw [size, List.replicate_succ, List.flatten_cons, ← what, List.append_assoc, List.append_assoc] at another
    have := end_and_more (m := 0) (hasEnds := hasEnds) (isFirst := isFirst) (by simpa using rest) (by simp)
      (fun first aligned => by
        rcases known first aligned with h | ⟨z, h⟩ | ⟨both, isLast, m, hbehind⟩
        · exact .inl h
        · exact .inr (.inl ⟨z, by
          rw [Nat.add_zero, areEnds, end_is_found (m := 0) (by rw [List.replicate_zero, List.nil_append]; exact another) false (by simp)]
          simp [areEnds]⟩)
        · refine .inr (.inr ⟨both, ?_, ?_, ?_⟩)
          · rw [Nat.add_zero, areEnds, end_is_found (m := 0) (by rw [List.replicate_zero, List.nil_append]; exact another) false (by simp)]
            simp [areEnds]
          · rw [Nat.add_zero, ← isLast]
            have rest' : Rest data (pos + (12 + if 0 < p.k then 1 else 0))
                ((List.replicate (count + 1) (bitsOf Gen.endOfLine ++ [true])).flatten ++ List.replicate m false) := by
              have hboth : (if 0 < p.k then [decide (0 ≤ p.k)] else []) = [true] := by simp [both]; omega
              rw [hbehind] at another
              simp only [hboth] at another
              simpa [List.replicate_succ, List.flatten_cons, List.append_assoc, both] using another
            exact areEnds_false_at_eof both (count + 1) m _ rest'
          · exact not_canBegin_of_end both (by simpa [List.append_assoc] using another)) (by simp +contextual) (by simp) (count + 1)
    obtain ⟨last, is, long, ends⟩ := next
    simp only [Nat.add_zero, ← size, is] at this
    refine ⟨_, this, by simp [long], ?_⟩
    rw [List.getLast?_cons, List.replicate_succ, List.flatten_cons, List.length_append, ← Nat.add_assoc]
    cases other : last.getLast? with
    | none => rw [other] at ends; exact absurd ends (by simp)
    | some value => rw [other] at ends; simpa using ends

theorem length_paint (count byte : Nat) (runs : List (Nat × Nat)) : (paint count byte runs).length = count := by
  induction count generalizing byte runs with
  | zero => rfl
  | succ count ih => simp [paint, ih]

/-- A line has as many bytes as its elements need. -/
theorem size_bytesOf (p : Parameters) (changes : Array Nat) : (bytesOf p changes).size = (p.columns + 7) / 8 := by
  unfold bytesOf
  simp only
  split <;> simp [ByteArray.size, length_paint]

/-- Behind a line there is its end, where that has to be there, or nothing. -/
theorem end_behind {data : ByteArray} {p : Parameters} {pos : Nat} {lines : List (List Nat)} {above : List Nat} {start : Nat} {bits : List Bool}
    (rest : Rest data pos bits) (shape : Shape p lines above start bits) (has : p.endOfLine = true) :
    (endOfLine? data true pos).isNone = false ∨ isOver data pos = true := by
  cases lines with
  | nil =>
    obtain ⟨m, _, rfl⟩ := shape
    cases closes : p.endOfBlock with
    | false =>
      simp only [closes, Bool.false_eq_true, ite_false, List.nil_append] at rest
      exact .inr (isOver_at_end rest)
    | true =>
      obtain ⟨n, more⟩ := last_pos p
      simp only [closes, ite_true, more, List.replicate_succ, List.flatten_cons, List.append_assoc] at rest
      have := end_is_found (m := 0) (by simpa using rest) true (by simp)
      exact .inl (by simp [this])
  | cons changes lines =>
    obtain ⟨m, isOne, behind, rfl, _⟩ := shape
    simp only [front, has, ite_true, List.append_assoc] at rest
    exact .inl (by simp [end_is_found rest true (fun _ => rfl)])

theorem next_line {data : ByteArray} {p : Parameters} (some : 0 < p.columns) (isOne : Bool) {above changes : List Nat} {state : State}
    (isAbove : IsLine p.columns above) (is : IsLine p.columns changes) (last : state.above = above.toArray) {pos : Nat} {bits : List Bool}
    (rest : Rest data pos (bitsOfAll (lineCode p.columns isOne above changes) ++ bits)) {lines : List (List Nat)} {start : Nat}
    (shape : Shape p lines changes start bits) :
    next data p (!isOne) state pos none = .ok { state with
      pos := pos + (bitsOfAll (lineCode p.columns isOne above changes)).length, above := changes.toArray, raw := none, rows := state.rows + 1,
      wasDamaged := false, output := state.output ++ bytesOf p changes.toArray } := by
  have found := line_comes_back some (p.k < 0) isOne isAbove is rest
  unfold next
  rw [last, found]
  simp only [bind, Except.bind]
  have right : (p.endOfLine && (endOfLine? data true (pos + (bitsOfAll (lineCode p.columns isOne above changes)).length)).isNone
      && !isOver data (pos + (bitsOfAll (lineCode p.columns isOne above changes)).length)) = false := by
    cases has : p.endOfLine with
    | false => rfl
    | true => rcases end_behind rest.behind shape has with h | h <;> simp [h]
  rw [right]
  rfl

theorem first_one {columns : Nat} (isOne : Bool) (above changes : List Nat) (behind : List Bool) :
    ∃ m < 8, ∃ more, bitsOfAll (lineCode columns isOne above changes) ++ behind = List.replicate m false ++ true :: more := by
  obtain ⟨m, small, more, is⟩ := code_begins (lineCode_ne columns isOne above changes) (lineCode_mem columns isOne above changes)
  exact ⟨m, small, more ++ behind, by rw [is]; simp⟩

theorem table_word_begins {data : ByteArray} {p : Parameters} (zero : p.k ≤ 0) {isOne : Bool} (one : p.k = 0 → isOne = true)
    (two : p.k < 0 → isOne = false) {pos : Nat} {word : Nat × Nat} {behind : List Bool} (rest : Rest data pos (bitsOf word ++ behind))
    (is : if isOne then ∃ length, (length, word) ∈ own false ++ Gen.long else ∃ mode, (mode, word) ∈ Gen.modes) : canBegin data p pos = true := by
  unfold canBegin
  simp only
  by_cases k : p.k = 0
  · rw [one k] at is
    obtain ⟨length, is⟩ := is
    have := run_word_comes_back is rest
    simp only [tableOf, Bool.false_eq_true, ite_false] at this
    simp [k, this]
  · have below : p.k < 0 := by omega
    rw [two below] at is
    obtain ⟨mode, is⟩ := is
    simp [below, mode_comes_back is rest]

/-- Where a line begins with a new byte, the zeros in front of it and those at its own beginning can look like an end of a line. They are not
taken for one, for no other one is behind them. -/
theorem no_ends_when_filled {data : ByteArray} {p : Parameters} (aligned : p.isByteAligned = true) (has : p.endOfLine = false) (zero : p.k ≤ 0)
    {isOne : Bool} (one : p.k = 0 → isOne = true) (two : p.k < 0 → isOne = false) {above changes : List Nat} {pos m : Nat}
    (fills : m = (8 - pos % 8) % 8) {lines : List (List Nat)} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ (bitsOfAll (lineCode p.columns isOne above changes) ++ behind)))
    (shape : Shape p lines changes (pos + (m + (bitsOfAll (lineCode p.columns isOne above changes)).length)) behind) (fuel : Nat) :
    ends data p false fuel pos true = [] := by
  obtain ⟨word, more, is, single, table⟩ := lineCode_head p.columns isOne above changes
  have mem := lineCode_mem p.columns isOne above changes
  rw [is] at rest shape mem
  obtain ⟨z, few, begins, cases⟩ := behind_first_one word (mem word List.mem_cons_self)
  have few := List.mem_range.1 few
  have long : word.1 = z + 1 + ((bitsOf word).drop (z + 1)).length := by
    have := congrArg List.length begins
    simp only [length_bitsOf, List.length_append, List.length_replicate, List.length_cons] at this
    omega
  generalize (bitsOf word).drop (z + 1) = tail at begins cases long
  have begins' : List.replicate m false ++ (bitsOfAll (word :: more) ++ behind)
      = List.replicate (m + z) false ++ true :: (tail ++ (bitsOfAll more ++ behind)) := by
    rw [bitsOfAll_cons, begins, ← List.replicate_append_replicate]
    simp only [List.append_assoc, List.cons_append]
  have whole := rest.behind
  rw [begins'] at rest
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [ends]
    cases found : endOfLine? data (p.isByteAligned || true && decide (0 ≤ p.k)) pos with
    | none => rfl
    | some next =>
      by_cases small : m + z < 11
      · rw [no_end_at_few rest small] at found
        exact absurd found (by simp)
      have place : next = pos + (m + z) + 1 := by
        have room := rest.length
        simp only [List.length_append, List.length_replicate, List.length_cons] at room
        simp only [endOfLine?] at found
        rw [zeros_up_to_one _ rest (by omega)] at found
        split at found
        · rw [Option.some.injEq] at found
          omega
        · exact absurd found (by simp)
      have here : Rest data next (tail ++ (bitsOfAll more ++ behind)) := by
        have := Rest.behind (a := List.replicate (m + z) false ++ [true]) (by simpa using rest)
        simp only [List.length_append, List.length_replicate, List.length_singleton] at this
        rw [place, Nat.add_assoc]
        exact this
      have no_other : endOfLine? data false next = none := by
        rcases cases with h | ⟨r, less, there⟩ | ⟨r, less, some, there, last⟩
        · omega
        · rw [there, List.append_assoc] at here
          exact no_end_at_few here (List.mem_range.1 less) _
        · have less := List.mem_range.1 less
          rw [there] at here long
          rw [List.length_replicate] at long
          cases more with
          | cons word' more =>
            obtain ⟨m', less', behind', is'⟩ := code_begins (List.cons_ne_nil word' more) fun w there => mem w (List.mem_cons_of_mem _ there)
            rw [is', List.append_assoc, ← List.append_assoc, List.replicate_append_replicate] at here
            exact no_end_at_few here (by omega) _
          | nil =>
            have last : r + (8 - word.1 % 8) % 8 ≤ 3 := by
              rcases last with h | h
              · rw [List.contains_iff_mem.2 (single rfl)] at h; exact absurd h (by decide)
              · exact h
            rw [bitsOfAll_nil, List.nil_append] at here
            cases lines with
            | nil =>
              obtain ⟨n, _, rfl⟩ := shape
              cases closes : p.endOfBlock with
              | false =>
                simp only [closes, Bool.false_eq_true, ite_false, List.nil_append, List.replicate_append_replicate] at here
                exact no_end_at_end here _
              | true =>
                obtain ⟨l, is'⟩ := last_pos p
                simp only [closes, ite_true, is', List.replicate_succ, List.flatten_cons, List.append_assoc] at here
                rw [show bitsOf Gen.endOfLine = List.replicate 11 false ++ [true] by decide, List.append_assoc, ← List.append_assoc,
                  List.replicate_append_replicate] at here
                exact no_exact_end here (by omega)
            | cons changes' lines =>
              obtain ⟨m', isOne', behind', rfl, fills', _⟩ := shape
              rw [Fills, ite_eq_left ⟨aligned, has⟩] at fills'
              simp only [bitsOfAll_cons, bitsOfAll_nil, List.append_nil, length_bitsOf] at fills'
              obtain ⟨m'', less', behind'', is'⟩ := first_one (columns := p.columns) isOne' changes changes' behind'
              have none : front p isOne' = [] := by simp [front, has]; omega
              rw [none, List.nil_append, is', ← List.append_assoc, ← List.append_assoc, List.replicate_append_replicate,
                List.replicate_append_replicate] at here
              exact no_end_at_few here (by omega) _
      have starts : canBegin data p (wholeBytes pos) = true := by
        rw [List.length_replicate, bitsOfAll_cons, List.append_assoc] at whole
        have := table_word_begins zero one two whole table
        rw [show pos + m = wholeBytes pos by unfold wholeBytes; omega] at this
        exact this
      have no_more : areEnds data p 1 next = false := by rw [areEnds, no_other]
      simp only [show ¬ 0 < p.k by omega, decide_false, Bool.false_and, Bool.false_eq_true, ite_false, aligned, starts, no_more]
      rfl

theorem modes_leading_zeros : ∀ pair ∈ Gen.modes,
    ∃ z ∈ List.range 8, bitsOf pair.2 = List.replicate z false ++ true :: (bitsOf pair.2).drop (z + 1)
      ∧ (z < 3
        ∨ (pair.1 = .pass ∧ z = 3 ∧ pair.2.1 = 4)
        ∨ (z = 4 ∧ pair.2.1 = 6)
        ∨ (z = 5 ∧ pair.2.1 = 7)) := by
  decide +kernel

theorem modes_after_skip : ∀ pair ∈ Gen.modes,
    (pair.1 = .vertical 0 ∧ bitsOf pair.2 = [true])
      ∨ ∃ r ∈ List.range 5, bitsOf pair.2 = false :: List.replicate r false ++ true :: (bitsOf pair.2).drop (r + 2) := by
  decide +kernel

theorem twoCode_head_pass (columns : Nat) (above : List Nat) (own : Nat) (a0 : Int) (isBlack : Bool) (changes : List Nat)
    (steps : (columns : Int) - a0 ≤ own) (most : a0 < columns) (inside : ∀ change ∈ changes, change < columns) :
    ∃ mode word more, twoCode columns above own a0 isBlack changes = word :: more ∧ (mode, word) ∈ Gen.modes
      ∧ (mode = .pass → ∃ mode' word' more', more = word' :: more' ∧ (mode', word') ∈ Gen.modes) := by
  cases own with
  | zero => omega
  | succ own =>
    unfold twoCode
    simp only
    let pred : Nat × Nat → Bool := fun x => decide (a0 < x.1) && decide ((x.2 % 2 = 1) = (isBlack = true))
    let b1 := ((above.zipIdx.filter pred).map (·.1)).headD columns
    let b2 := (above.find? (b1 < ·)).getD columns
    split
    · rename_i isPass
      change b2 < changes.headD columns at isPass
      have a1_le : changes.headD columns ≤ columns := by
        cases changes with
        | nil => exact Nat.le_refl _
        | cons c _ => exact Nat.le_of_lt (inside c List.mem_cons_self)
      have b1_gt : a0 < (b1 : Int) := by
        change a0 < (((above.zipIdx.filter pred).map (·.1)).headD columns : Nat)
        cases h : ((above.zipIdx.filter pred).map (·.1)) with
        | nil => exact most
        | cons x _ =>
          simp only [List.headD_cons]
          have mem : x ∈ ((above.zipIdx.filter pred).map (·.1)) := by rw [h]; simp
          obtain ⟨⟨place, i⟩, hmem, rfl⟩ := List.mem_map.1 mem
          have := (List.mem_filter.1 hmem).2
          simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
      have b2_gt : a0 < (b2 : Int) := by
        change a0 < ((above.find? (b1 < ·)).getD columns : Nat)
        cases hf : above.find? (b1 < ·) with
        | none => exact most
        | some x =>
          have hx := List.find?_some hf
          simp only [decide_eq_true_eq] at hx
          simp only [Option.getD_some]
          omega
      cases own with
      | zero => omega
      | succ own' =>
        obtain ⟨mode', word', more', eq', mem'⟩ := twoCode_head columns above own' _ isBlack changes
        exact ⟨.pass, _, _, rfl, modeWord_mem.1 .pass (by decide), fun _ => ⟨mode', word', more', eq', mem'⟩⟩
    · split
      · rename_i near
        exact ⟨_, _, _, rfl, vertical_mem (by simpa using near), by simp⟩
      · exact ⟨.horizontal, _, _, rfl, modeWord_mem.1 .horizontal (by decide), by simp⟩

/-- Where both ways of coding are used and lines begin with new bytes without ends of lines, the padding zeros, the tag bit, and the first
mode word of a 2-D line can look like an end of a line. It is not taken for one because either no second end follows or the picture's end
stands right behind it. -/
theorem no_ends_when_filled_kpos {data : ByteArray} {p : Parameters} (aligned : p.isByteAligned = true) (has : p.endOfLine = false)
    (both : 0 < p.k) (some : 0 < p.columns) {above changes : List Nat} (is : IsLine p.columns changes) {pos m : Nat}
    (fills : m = (8 - pos % 8) % 8) {lines : List (List Nat)} {behind : List Bool}
    (rest : Rest data pos (List.replicate m false ++ ([false] ++ (bitsOfAll (lineCode p.columns false above changes) ++ behind))))
    (shape : Shape p lines changes (pos + (m + (1 + (bitsOfAll (lineCode p.columns false above changes)).length))) behind) (fuel : Nat) :
    ends data p false fuel pos true = [] := by
  obtain ⟨mode, word, more, isCode, modeMem, passNext⟩ :=
    twoCode_head_pass p.columns above (2 * p.columns + 2) (-1) false changes (by omega) (by omega) is.2
  change lineCode p.columns false above changes = word :: more at isCode
  have mem := lineCode_mem p.columns false above changes
  rw [isCode] at rest shape mem
  have end_of_line_ok :
      ∀ {next : Nat},
        (8 - (pos + (m + (1 + (bitsOfAll (word :: more)).length))) % 8) % 8 ≤ 2 →
        Rest data next behind →
        areEnds data p 1 next = false ∨ areEnds data p p.last next = true := by
    intro next hm' hnext1
    cases lines with
    | nil =>
      obtain ⟨n, _, rfl⟩ := shape
      cases closes : p.endOfBlock with
      | false =>
        simp only [closes, Bool.false_eq_true, ite_false, List.nil_append] at hnext1
        exact .inl (by rw [areEnds, no_end_at_end hnext1])
      | true =>
        simp only [closes, ite_true, both] at hnext1
        exact .inr (areEnds_of_closes both p.last next hnext1)
    | cons changes' lines' =>
      obtain ⟨m', isOne', behind', rfl, fills', _⟩ := shape
      rw [Fills, ite_eq_left ⟨aligned, has⟩] at fills'
      have hm'_le : m' ≤ 2 := by omega
      obtain ⟨m'', less'', behind'', is''⟩ := first_one (columns := p.columns) isOne' changes changes' behind'
      have hfront : front p isOne' = [isOne'] := by simp [front, has, both]
      rw [hfront, List.singleton_append, is''] at hnext1
      cases isOne' with
      | true =>
        exact .inl (by rw [areEnds, no_end_at_few (by simpa [List.append_assoc] using hnext1) (by omega)])
      | false =>
        have : List.replicate m' false ++ false :: (List.replicate m'' false ++ true :: behind'')
            = List.replicate (m' + 1 + m'') false ++ true :: behind'' := by
          simp [← List.replicate_append_replicate, List.replicate_succ, List.append_assoc, Nat.add_assoc]
        rw [this] at hnext1
        exact .inl (by rw [areEnds, no_end_at_few hnext1 (by omega)])
  have word_tail_ok :
      ∀ {next : Nat} {tailWords : List (Nat × Nat)},
        (∀ w ∈ tailWords, w ∈ lineWords) →
        (tailWords = [] → (8 - (pos + (m + (1 + (bitsOfAll (word :: more)).length))) % 8) % 8 ≤ 2) →
        Rest data next (bitsOfAll tailWords ++ behind) →
        areEnds data p 1 next = false ∨ areEnds data p p.last next = true := by
    intro next tailWords hmem hnil hnext1
    cases tailWords with
    | nil =>
      rw [bitsOfAll_nil, List.nil_append] at hnext1
      exact end_of_line_ok (hnil rfl) hnext1
    | cons w ws =>
      obtain ⟨s, hs, t, heq⟩ := code_begins (List.cons_ne_nil w ws) hmem
      rw [heq, List.append_assoc] at hnext1
      exact .inl (by rw [areEnds, no_end_at_few hnext1 (by omega)])
  obtain ⟨z, few, begins, cases⟩ := modes_leading_zeros (mode, word) modeMem
  have few := List.mem_range.1 few
  simp only at begins cases
  have long : word.1 = z + 1 + ((bitsOf word).drop (z + 1)).length := by
    have := congrArg List.length begins
    simp only [length_bitsOf, List.length_append, List.length_replicate, List.length_cons] at this
    omega
  generalize (bitsOf word).drop (z + 1) = tail at begins cases long
  have whole := rest.behind
  have begins' : List.replicate m false ++ ([false] ++ (bitsOfAll (word :: more) ++ behind))
      = List.replicate (m + 1 + z) false ++ true :: (tail ++ (bitsOfAll more ++ behind)) := by
    rw [bitsOfAll_cons, begins]
    simp [← List.replicate_append_replicate, List.replicate_succ, List.append_assoc, Nat.add_assoc]
  rw [begins'] at rest
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [ends]
    cases found : endOfLine? data (p.isByteAligned || true && decide (0 ≤ p.k)) pos with
    | none => rfl
    | some next =>
      by_cases small : m + 1 + z < 11
      · rw [no_end_at_few rest small] at found
        exact absurd found (by simp)
      have place : next = pos + (m + 1 + z) + 1 := by
        have room := rest.length
        simp only [List.length_append, List.length_replicate, List.length_cons] at room
        simp only [endOfLine?] at found
        rw [zeros_up_to_one _ rest (by omega)] at found
        split at found
        · rw [Option.some.injEq] at found
          omega
        · exact absurd found (by simp)
      have here : Rest data next (tail ++ (bitsOfAll more ++ behind)) := by
        have := Rest.behind (a := List.replicate (m + 1 + z) false ++ [true]) (by simpa using rest)
        simp only [List.length_append, List.length_replicate, List.length_singleton] at this
        rw [place, Nat.add_assoc]
        exact this
      have room : next < 8 * data.size := by
        have hlen := here.length
        have hne : tail ++ (bitsOfAll more ++ behind) ≠ [] := by
          rcases cases with h | ⟨hpass, _, _⟩ | ⟨hz, hw1⟩ | ⟨hz, hw1⟩
          · omega
          · intro h
            rw [List.append_eq_nil_iff, List.append_eq_nil_iff] at h
            obtain ⟨_, word', more', heq, modeMem'⟩ := passNext hpass
            rw [heq, bitsOfAll_cons, List.append_eq_nil_iff] at h
            have hwl : 0 < word'.1 := (lineWords_fit word' (mode_is_lineWord modeMem')).2
            have := congrArg List.length h.2.1.1
            simp only [length_bitsOf, List.length_nil] at this
            omega
          · intro h; rw [List.append_eq_nil_iff] at h; have := congrArg List.length h.1; rw [List.length_nil] at this; omega
          · intro h; rw [List.append_eq_nil_iff] at h; have := congrArg List.length h.1; rw [List.length_nil] at this; omega
        have hpos : 0 < (tail ++ (bitsOfAll more ++ behind)).length := List.length_pos_iff.2 hne
        omega
      have starts : canBegin data p (wholeBytes pos) = true := by
        rw [List.length_replicate, List.singleton_append] at whole
        have hfirst := whole.bits 0 (by simp)
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hfirst
        have hmodeRest : Rest data (pos + m + 1) (bitsOf word ++ (bitsOfAll more ++ behind)) := by
          have hb := Rest.behind (a := [false]) (by simpa [bitsOfAll_cons, List.append_assoc] using whole)
          simpa using hb
        have hmode := mode_comes_back modeMem hmodeRest
        have hwb : pos + m = wholeBytes pos := by unfold wholeBytes; omega
        unfold canBegin
        simp only [show ¬ p.k < 0 by omega, show ¬ p.k = 0 by omega, ite_false, ← hwb, ← hfirst, Bool.false_eq_true, hmode]
      have hdisj : areEnds data p 1 (next + 1) = false ∨ areEnds data p p.last (next + 1) = true := by
        rcases cases with h | ⟨hpass, hz, hw1⟩ | ⟨hz, hw1⟩ | ⟨hz, hw1⟩
        · omega
        · obtain ⟨mode', word', more', hmore, modeMem'⟩ := passNext hpass
          have htail : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [htail, List.nil_append, hmore, bitsOfAll_cons, List.append_assoc] at here
          rcases modes_after_skip (mode', word') modeMem' with ⟨_, hw'⟩ | ⟨r, hr, hw'⟩
          · rw [hw', List.singleton_append] at here
            refine word_tail_ok (fun x hx => by rw [hmore] at mem; exact mem x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
              (fun hnil => ?_) (by simpa using here.behind (a := [true]))
            have hw'_len : word'.1 = 1 := by
              have := congrArg List.length hw'
              simpa [length_bitsOf] using this
            rw [hmore, hnil, bitsOfAll_cons, bitsOfAll_cons, bitsOfAll_nil, List.append_nil, List.length_append, length_bitsOf, length_bitsOf, hw'_len, hw1]
            omega
          · have hr := List.mem_range.1 hr
            rw [hw'] at here
            have hnext1 : Rest data (next + 1) (List.replicate r false ++ true :: ((bitsOf word').drop (r + 2) ++ (bitsOfAll more' ++ behind))) := by
              simpa [List.append_assoc] using here.behind (a := [false])
            exact .inl (by rw [areEnds, no_end_at_few hnext1 (by omega)])
        · cases htail : tail with
          | nil => rw [htail, List.length_nil] at long; omega
          | cons b bs =>
            have hbs : bs = [] := by
              rw [htail, List.length_cons] at long
              exact List.length_eq_zero_iff.1 (by omega)
            subst hbs; rw [htail, List.singleton_append] at here
            refine word_tail_ok (fun x hx => mem x (List.mem_cons_of_mem _ hx)) (fun hnil => ?_) (by simpa using here.behind (a := [b]))
            rw [hnil, bitsOfAll_cons, bitsOfAll_nil, List.append_nil, length_bitsOf, hw1]
            omega
        · cases htail : tail with
          | nil => rw [htail, List.length_nil] at long; omega
          | cons b bs =>
            have hbs : bs = [] := by
              rw [htail, List.length_cons] at long
              exact List.length_eq_zero_iff.1 (by omega)
            subst hbs; rw [htail, List.singleton_append] at here
            refine word_tail_ok (fun x hx => mem x (List.mem_cons_of_mem _ hx)) (fun hnil => ?_) (by simpa using here.behind (a := [b]))
            rw [hnil, bitsOfAll_cons, bitsOfAll_nil, List.append_nil, length_bitsOf, hw1]
            omega
      simp only [both, decide_true, Bool.true_and, room, ite_true, aligned, starts]
      rcases hdisj with h | h <;> simp [h]

theorem lines_come_back {data : ByteArray} {p : Parameters} (some : 0 < p.columns)
    {atMost : Nat} (lines : List (List Nat)) {above : List Nat} {bits : List Bool} {state : State} {fuel : Nat}
    (are : ∀ changes ∈ lines, IsLine p.columns changes) (isAbove : IsLine p.columns above) (last : state.above = above.toArray)
    (plain : state.raw = none) (rest : Rest data state.pos bits) (shape : Shape p lines above state.pos bits) (enough : lines.length < fuel)
    (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = state.rows + lines.length)
    (room : state.output.size + lines.length * ((p.columns + 7) / 8) ≤ atMost) (quiet : p.endOfLine = false → state.hasEnds = false) :
    Fax.lines data p atMost fuel state = .ok (lines.foldl (fun output changes => output ++ bytesOf p changes.toArray) state.output, data.size) := by
  induction lines generalizing above bits state fuel with
  | nil =>
    obtain ⟨fuel, rfl⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨m, small, rfl⟩ := shape
    rw [Fax.lines]
    have few : p.last ≠ 0 := by have ⟨n, is⟩ := last_pos p; omega
    simp only [plain]
    cases closes : p.endOfBlock with
    | false =>
      simp only [closes, Bool.false_eq_true, ite_false, List.nil_append] at rest
      have size := rest.length
      rw [List.length_replicate] at size
      have whole : wholeBytes state.pos / 8 = data.size := by unfold wholeBytes; omega
      simp only [no_ends_at_end rest, isOver_at_end rest, List.length_nil, List.getLast?_nil, Option.map_none, Option.getD_none,
        Nat.le_zero, few, ite_false, ite_true, whole, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, List.foldl_nil]
      split <;> rfl
    | true =>
      obtain ⟨n, more⟩ := last_pos p
      simp only [closes, ite_true, more] at rest
      obtain ⟨own, is, long, ends⟩ := ends_that_close (hasEnds := p.endOfLine || state.hasEnds) (isFirst := true)
        (n + 1) (fun _ _ => by
          by_cases both : 0 < p.k
          · exact .inr (.inr ⟨both, by omega, m, rfl⟩)
          · exact .inr (.inl ⟨by omega, by omega⟩)) rest
      rw [show n + 1 + 1 = n + 2 from rfl] at ends
      have size := rest.length
      rw [List.length_append, List.length_replicate] at size
      simp only [more, is, long, ends, Nat.le_refl, ite_true, Option.getD_some, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false,
        List.foldl_nil]
      congr 2
      unfold wholeBytes
      omega
  | cons changes lines ih =>
    obtain ⟨fuel, rfl⟩ : ∃ more, fuel = more + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨m, isOne, behind, rfl, fills, zero, below, shape⟩ := shape
    have is := are changes List.mem_cons_self
    simp only [List.length_cons, Nat.succ_mul] at enough rows room
    have rows' : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = state.rows + 1 + lines.length := by
      rcases rows with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (by omega))
    have going : (!p.endOfBlock && decide (p.rows ≠ 0) && decide (p.rows ≤ state.rows)) = false := by
      rcases rows with h | h | h
      · simp [h]
      · simp [h]
      · rw [decide_eq_false (by omega : ¬ p.rows ≤ state.rows), Bool.and_false]
    rw [Fax.lines]
    simp only [going, Bool.false_eq_true, ite_false, plain]
    obtain ⟨n, more⟩ := last_pos p
    obtain ⟨z, small, others, begins⟩ := first_one (columns := p.columns) isOne above changes behind
    cases has : p.endOfLine with
    | true =>
      rw [Fills, ite_eq_right (by simp [has])] at fills
      simp only [front, has, ite_true] at rest
      have found := end_and_more (hasEnds := p.endOfLine || state.hasEnds) (isFirst := true) rest (fun is => by
        rcases (fills is).2 with h | h <;> simp [h]) (fun _ _ => .inl (by simp [has])) zero below (n + 1)
      have tag : (bitsOf Gen.endOfLine ++ if 0 < p.k then [isOne] else []).length = 12 + if 0 < p.k then 1 else 0 := by
        rw [List.length_append, length_bitsOf]
        split <;> rfl
      have here := rest.behind.behind
      rw [tag, List.length_replicate] at here
      have place : state.pos + (m + ((front p isOne).length + (bitsOfAll (lineCode p.columns isOne above changes)).length))
          = state.pos + m + (12 + if 0 < p.k then 1 else 0) + (bitsOfAll (lineCode p.columns isOne above changes)).length := by
        simp only [front, has, ite_true, tag]
        omega
      rw [place] at shape
      generalize state.pos + m + (12 + if 0 < p.k then 1 else 0) = start at found here shape
      have begin' := here
      rw [begins] at begin'
      rw [no_ends begin' (by omega)] at found
      simp only [has, Bool.true_or] at found
      simp only [more, found, Bool.true_or, List.length_singleton, List.getLast?_singleton, Option.map_some, Option.getD_some, isOver_at_one begin',
        show ¬ n + 2 ≤ 1 by omega, Bool.false_eq_true, ite_false, show ¬ atMost < state.output.size + (p.columns + 7) / 8 by omega]
      rw [next_line some isOne isAbove is (by exact last) here shape]
      simp only [bind, Except.bind, List.isEmpty_cons, Bool.not_false, Bool.or_true]
      exact ih (fun c there => are c (List.mem_cons_of_mem _ there)) is rfl rfl here.behind shape (by omega)
        rows' (by simp only [ByteArray.size_append, size_bytesOf]; omega) (by simp [has])
    | false =>
      cases is' : p.isByteAligned with
      | true =>
        rw [Fills, ite_eq_left ⟨is', has⟩] at fills
        by_cases both : 0 < p.k
        · have hfront : front p isOne = [isOne] := by simp [front, has, both]
          rw [hfront] at rest
          rw [hfront, List.length_singleton] at shape
          have here := rest.behind.behind
          rw [List.length_replicate, List.length_singleton] at here
          have hwb : state.pos + m = wholeBytes state.pos := by unfold wholeBytes; omega
          have htag : bitAt data (wholeBytes state.pos) = isOne := by
            have := rest.behind.bits 0 (by simp)
            simp only [List.length_replicate, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at this
            rw [← hwb, ← this]
          have found : ends data p false p.last state.pos true = [] := by
            cases isOne with
            | true =>
              have begin' := rest
              simp only [List.cons_append] at begin'
              exact no_ends begin' (by omega) _
            | false => exact no_ends_when_filled_kpos is' has both some is fills rest shape _
          have begin' := rest
          rw [begins] at begin'
          have isOverFalse : isOver data state.pos = false := by
            cases isOne with
            | true => exact isOver_at_one (by simpa using begin')
            | false =>
              exact isOver_at_one (m := m + 1 + z) (by
                simpa [← List.replicate_append_replicate, List.replicate_succ, List.append_assoc, Nat.add_assoc] using begin')
          rw [hwb] at here
          have hshape : Shape p lines changes (wholeBytes state.pos + 1 + (bitsOfAll (lineCode p.columns isOne above changes)).length) behind := by
            rw [show wholeBytes state.pos + 1 + (bitsOfAll (lineCode p.columns isOne above changes)).length
              = state.pos + (m + (1 + (bitsOfAll (lineCode p.columns isOne above changes)).length)) by omega]
            exact shape
          simp only [quiet has, Bool.or_self, found, isOverFalse, List.length_nil, List.getLast?_nil, Option.map_none, Option.getD_none,
            Bool.false_eq_true, ite_false, ite_true, both, htag,
            show ¬ p.last ≤ 0 by omega, show ¬ atMost < state.output.size + (p.columns + 7) / 8 by omega]
          rw [next_line some isOne isAbove is (by exact last) here hshape]
          simp only [bind, Except.bind]
          exact ih (fun c there => are c (List.mem_cons_of_mem _ there)) is rfl rfl here.behind hshape (by omega)
            rows' (by simp only [ByteArray.size_append, size_bytesOf]; omega) (by simp)
        · have zero' : p.k ≤ 0 := by omega
          have none : front p isOne = [] := by simp [front, has, both]
          rw [none, List.nil_append] at rest
          rw [none, List.length_nil, Nat.zero_add] at shape
          have here := rest.behind
          have found := no_ends_when_filled is' has zero' zero below fills rest shape
          have begin' := rest
          rw [begins, ← List.append_assoc, List.replicate_append_replicate] at begin'
          simp only [quiet has, Bool.or_self, found, isOver_at_one begin', List.length_nil, List.getLast?_nil, Option.map_none, Option.getD_none, more,
            show ¬ n + 2 ≤ 0 by omega, Bool.false_eq_true, ite_false, ite_true, both,
            show ¬ atMost < state.output.size + (p.columns + 7) / 8 by omega]
          rw [List.length_replicate, show state.pos + m = wholeBytes state.pos by unfold wholeBytes; omega] at here
          rw [← Nat.add_assoc, show state.pos + m = wholeBytes state.pos by unfold wholeBytes; omega] at shape
          rw [show decide (p.k < 0) = !isOne by
            by_cases k : p.k = 0
            · simp [zero k, k]
            · have : p.k < 0 := by omega
              simp [below this, this], next_line some isOne isAbove is (by exact last) here shape]
          simp only [bind, Except.bind]
          exact ih (fun c there => are c (List.mem_cons_of_mem _ there)) is rfl rfl here.behind shape (by omega)
            rows' (by simp only [ByteArray.size_append, size_bytesOf]; omega) (by simp)
      | false =>
        rw [Fills, ite_eq_right (by simp [is'])] at fills
        have none : m = 0 := by
          by_cases none : m = 0
          · exact none
          · have := (fills none).1
            rw [has] at this
            exact absurd this (by decide)
        subst none
        have place : state.pos + (0 + ((front p isOne).length + (bitsOfAll (lineCode p.columns isOne above changes)).length))
            = state.pos + (if 0 < p.k then [isOne] else []).length + (bitsOfAll (lineCode p.columns isOne above changes)).length := by
          simp only [front, has, Bool.false_eq_true, ite_false, List.nil_append]
          omega
        rw [place] at shape
        simp only [front, has, Bool.false_eq_true, ite_false, List.nil_append, List.replicate_zero] at rest
        have start : ∃ y < 11, ∃ others, (if 0 < p.k then [isOne] else []) ++ (bitsOfAll (lineCode p.columns isOne above changes) ++ behind)
            = List.replicate y false ++ true :: others := by
          rw [begins]
          split
          · cases isOne with
            | true => exact ⟨0, by omega, _, rfl⟩
            | false => exact ⟨z + 1, by omega, others, by simp [List.replicate_succ]⟩
          · exact ⟨z, by omega, others, rfl⟩
        obtain ⟨y, few, others, begins⟩ := start
        have begin' := rest
        rw [begins] at begin'
        have here := rest.behind
        simp only [no_ends begin' few, isOver_at_one begin', List.length_nil, List.getLast?_nil, Option.map_none, Option.getD_none, more,
          show ¬ n + 2 ≤ 0 by omega, Bool.false_eq_true, ite_false, show ¬ atMost < state.output.size + (p.columns + 7) / 8 by omega]
        have way : (if 0 < p.k then (state.pos + 1, !bitAt data state.pos) else (state.pos, decide (p.k < 0)))
            = (state.pos + (if 0 < p.k then [isOne] else []).length, !isOne) := by
          by_cases both : 0 < p.k
          · simp only [both, ite_true, List.singleton_append] at rest ⊢
            have := rest.bits 0 (by simp)
            simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at this
            rw [← this]
            rfl
          · simp only [both, ite_false, List.length_nil, Nat.add_zero, Prod.mk.injEq, true_and]
            by_cases k : p.k = 0
            · simp [zero k, k]
            · have : p.k < 0 := by omega
              simp [below this, this]
        rw [way]
        simp only
        rw [next_line some isOne isAbove is (by exact last) here shape]
        simp only [bind, Except.bind]
        exact ih (fun c there => are c (List.mem_cons_of_mem _ there)) is rfl rfl here.behind shape (by omega)
          rows' (by simp only [ByteArray.size_append, size_bytesOf]; omega) (fun is => by simp [quiet is])

/-! ## 10. Pictures as the encoder writes them -/

/-- Zeros that the writer adds, as many as it likes. -/
theorem wrote_zeros {bits : Bits} {own : List Bool} (wrote : Wrote bits own) (count : Nat) :
    Wrote (bits.add count 0) (own ++ List.replicate count false) := by
  rw [← bitsOf_zeros]
  exact wrote_add (word := (count, 0)) wrote (Nat.two_pow_pos _)

theorem wrote_tag {p : Parameters} {bits : Bits} {own : List Bool} (wrote : Wrote bits own) (isOne : Bool) :
    Wrote (if 0 < p.k then bits.add 1 (if isOne then 1 else 0) else bits) (own ++ if 0 < p.k then [isOne] else []) := by
  split
  · have := wrote_add (word := (1, if isOne then 1 else 0)) wrote (by cases isOne <;> decide)
    rw [show bitsOf (1, if isOne then 1 else 0) = [isOne] by cases isOne <;> decide] at this
    exact this
  · simpa using wrote

theorem wrote_line {bits : Bits} {own : List Bool} (wrote : Wrote bits own) (columns : Nat) (isOne : Bool) (above changes : List Nat) :
    Wrote (if isOne then Encode.one columns changes bits else Encode.two columns above (2 * columns + 2) (-1) false changes bits)
      (own ++ bitsOfAll (lineCode columns isOne above changes)) := by
  have := wrote_all wrote (lineCode columns isOne above changes) fun word is => (lineWords_fit word (lineCode_mem _ _ _ _ word is)).1
  rw [encode_one, encode_two]
  cases isOne <;> exact this

theorem wrote_ends {p : Parameters} (count : Nat) {bits : Bits} {own : List Bool} (wrote : Wrote bits own) :
    Wrote ((List.range count).foldl (init := bits) fun bits _ =>
        if 0 < p.k then (Encode.add bits Gen.endOfLine).add 1 (if true then 1 else 0) else Encode.add bits Gen.endOfLine)
      (own ++ (List.replicate count (bitsOf Gen.endOfLine ++ if 0 < p.k then [true] else [])).flatten) := by
  induction count with
  | zero => simpa using wrote
  | succ count ih =>
    rw [List.range_succ, List.foldl_append, List.replicate_succ', List.flatten_append]
    simp only [List.foldl_cons, List.foldl_nil, List.flatten_singleton]
    have := wrote_tag (p := p) (wrote_add (word := Gen.endOfLine) ih (by decide)) true
    simpa only [List.append_assoc] using this

/-- What the writer puts in front of a line. -/
def before (p : Parameters) (fill : Encode.Fill) (isOne : Bool) (bits : Bits) : Bits :=
  let withTag (isOne : Bool) (bits : Bits) : Bits := if 0 < p.k then bits.add 1 (if isOne then 1 else 0) else bits
  let bits := if p.isByteAligned then Encode.aligned 0 bits else bits
  if !p.endOfLine then withTag isOne bits
  else
    let bits := match fill with
      | .toItsEnd => Encode.aligned (Gen.endOfLine.1 + if 0 < p.k then 1 else 0) bits
      | .toItsBeginning => Encode.aligned 0 bits
      | .zeros count => bits.add count 0
    withTag isOne (Encode.add bits Gen.endOfLine)

theorem wrote_before {p : Parameters} {fill : Encode.Fill}
    (fills : p.endOfLine = true → p.k < 0 → p.isByteAligned = false → fill = .zeros 0) (isOne : Bool) {bits : Bits} {own : List Bool}
    (wrote : Wrote bits own) :
    ∃ m, Wrote (before p fill isOne bits) (own ++ (List.replicate m false ++ front p isOne)) ∧ Fills p own.length m := by
  unfold before front Fills
  cases has : p.endOfLine with
  | false =>
    cases aligned : p.isByteAligned with
    | false => exact ⟨0, by simpa using wrote_tag (p := p) wrote isOne, by simp⟩
    | true =>
      refine ⟨(8 - (bits.count + 0) % 8) % 8, ?_, ?_⟩
      · simpa [Encode.aligned] using wrote_tag (p := p) (wrote_zeros wrote ((8 - (bits.count + 0) % 8) % 8)) isOne
      · have := wrote.length
        simp only [and_self, ite_true]
        omega
  | true =>
    obtain ⟨a, first⟩ : ∃ a, Wrote (if p.isByteAligned then Encode.aligned 0 bits else bits) (own ++ List.replicate a false)
        ∧ (a ≠ 0 → p.isByteAligned = true) := by
      split
      · exact ⟨_, wrote_zeros wrote _, fun _ => by assumption⟩
      · exact ⟨0, by simpa using wrote, by simp⟩
    obtain ⟨first, only⟩ := first
    generalize (if p.isByteAligned then Encode.aligned 0 bits else bits) = bits at first
    obtain ⟨b, second, only'⟩ : ∃ b, Wrote (match fill with
          | .toItsEnd => Encode.aligned (Gen.endOfLine.1 + if 0 < p.k then 1 else 0) bits
          | .toItsBeginning => Encode.aligned 0 bits
          | .zeros count => bits.add count 0) (own ++ List.replicate a false ++ List.replicate b false)
        ∧ (b ≠ 0 → 0 ≤ p.k ∨ p.isByteAligned = true) := by
      by_cases free : 0 ≤ p.k ∨ p.isByteAligned = true
      · cases fill <;> exact ⟨_, wrote_zeros first _, fun _ => free⟩
      · have ⟨below, unaligned⟩ := not_or.1 free
        rw [fills has (by omega) (by simpa using unaligned)]
        exact ⟨0, wrote_zeros first 0, by simp⟩
    refine ⟨a + b, ?_, by
      rw [ite_eq_right (by simp)]
      refine fun some => ⟨rfl, ?_⟩
      by_cases none : a = 0
      · exact only' (by omega)
      · exact .inr (only none)⟩
    have := wrote_tag (p := p) (wrote_add (word := Gen.endOfLine) second (by decide)) isOne
    simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    simpa only [List.append_assoc, List.replicate_append_replicate, ← List.replicate_append_replicate] using this

theorem wrote_lines {p : Parameters} {fill : Encode.Fill}
    (fills : p.endOfLine = true → p.k < 0 → p.isByteAligned = false → fill = .zeros 0) (lines : List (List Nat)) (i : Nat) (above : List Nat)
    {bits : Bits} {own : List Bool} (wrote : Wrote bits own) :
    ∃ behind, Wrote ((lines.zipIdx i).foldl (init := (bits, above)) fun (bits, above) (changes, i) =>
        let isOne := p.k = 0 || 0 < p.k && i % p.k.toNat = 0
        let bits := before p fill isOne bits
        (if isOne then Encode.one p.columns changes bits else Encode.two p.columns above (2 * p.columns + 2) (-1) false changes bits, changes)).1
      (own ++ behind) ∧ ∀ last, Closes p last → Shape p lines above own.length (behind ++ last) := by
  induction lines generalizing i above bits own with
  | nil => exact ⟨[], by simpa using wrote, fun last closes => closes⟩
  | cons changes lines ih =>
    rw [List.zipIdx_cons, List.foldl_cons]
    generalize way : (decide (p.k = 0) || decide (0 < p.k) && decide (i % p.k.toNat = 0)) = isOne
    obtain ⟨m, first, only⟩ := wrote_before fills isOne wrote
    obtain ⟨behind, all, shape⟩ := ih (i + 1) changes (wrote_line first p.columns isOne above changes)
    refine ⟨List.replicate m false ++ (front p isOne ++ (bitsOfAll (lineCode p.columns isOne above changes) ++ behind)), ?_, fun last closes => ?_⟩
    · simpa only [way, List.append_assoc] using all
    · refine ⟨m, isOne, behind ++ last, by simp only [List.append_assoc], only, fun zero => ?_, fun below => ?_, ?_⟩
      · rw [← way]; simp [zero]
      · rw [← way]; simp; omega
      · have := shape last closes
        simp only [List.length_append, List.length_replicate, Nat.add_assoc] at this
        exact this

/-- The bits of a picture are those that `Shape` says. -/
theorem rest_picture {p : Parameters} {fill : Encode.Fill}
    (fills : p.endOfLine = true → p.k < 0 → p.isByteAligned = false → fill = .zeros 0) (lines : List (List Nat)) :
    ∃ bits, Rest (Encode.picture p lines fill) 0 bits ∧ Shape p lines [] 0 bits := by
  obtain ⟨behind, all, shape⟩ := wrote_lines fills lines 0 [] wrote_nothing
  unfold Encode.picture
  simp only
  cases closes : p.endOfBlock with
  | false =>
    obtain ⟨m, small, rest⟩ := rest_aligned all
    refine ⟨_, rest, ?_⟩
    rw [List.nil_append]
    exact shape _ ⟨m, small, by simp [closes]⟩
  | true =>
    obtain ⟨m, small, rest⟩ := rest_aligned (wrote_ends (p := p) p.last all)
    refine ⟨_, rest, ?_⟩
    rw [List.nil_append, List.append_assoc]
    exact shape _ ⟨m, small, by simp [closes]⟩

/-- spec 070 FR5, FR22: the decoder undoes the encoder. -/
theorem decode_picture (p : Parameters) (lines : List (List Nat)) (fill : Encode.Fill) (atMost : Nat) (some : 0 < p.columns)
    (are : ∀ changes ∈ lines, IsLine p.columns changes)
    (fills : p.endOfLine = true → p.k < 0 → p.isByteAligned = false → fill = .zeros 0)
    (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = lines.length) (room : lines.length * ((p.columns + 7) / 8) ≤ atMost) :
    decode (Encode.picture p lines fill) p atMost
      = .ok (lines.foldl (fun output changes => output ++ bytesOf p changes.toArray) .empty, (Encode.picture p lines fill).size) := by
  obtain ⟨bits, rest, shape⟩ := rest_picture fills lines
  unfold decode
  rw [ite_eq_right (by omega)]
  have many (lines : List (List Nat)) (above : List Nat) (pos : Nat) (bits : List Bool) (shape : Shape p lines above pos bits) :
      lines.length ≤ bits.length := by
    induction lines generalizing above pos bits with
    | nil => exact Nat.zero_le _
    | cons changes lines ih =>
      obtain ⟨m, isOne, behind, rfl, _, _, _, shape⟩ := shape
      have := ih _ _ _ shape
      have := length_le_bits _ (lineCode_mem p.columns isOne above changes)
      have := List.length_pos_iff.2 (lineCode_ne p.columns isOne above changes)
      simp only [List.length_append, List.length_cons]
      omega
  have := many _ _ _ _ shape
  have := rest.length
  exact lines_come_back some lines are ⟨.nil, by simp⟩ rfl rfl rest shape (by omega) (by simpa using rows)
    (by simpa using room) (fun _ => rfl)

/-! ## 11. No more than is allowed -/

theorem size_next {data : ByteArray} {p : Parameters} {isTwo : Bool} {state after : State} {pos : Nat} {raw : Option (List Raw)}
    (is : next data p isTwo state pos raw = .ok after) : after.output.size = state.output.size + (p.columns + 7) / 8 := by
  unfold next at is
  simp only at is
  split at is
  · cases is
    simp only [ByteArray.size_append, size_bytesOf]
  · split at is
    · cases is
    · cases is
      simp only [ByteArray.size_append, size_bytesOf]

theorem size_lines {data : ByteArray} {p : Parameters} {atMost : Nat} (fuel : Nat) {state : State} (few : state.output.size ≤ atMost)
    {output : ByteArray} {count : Nat} (is : Fax.lines data p atMost fuel state = .ok (output, count)) : output.size ≤ atMost := by
  induction fuel generalizing state with
  | zero => cases is
  | succ fuel ih =>
    -- A line is read only if there is room for its bytes.
    have line {state' : State} {isTwo : Bool} {pos : Nat} {raw : Option (List Raw)}
        (is : (do Fax.lines data p atMost fuel (← next data p isTwo state' pos raw) : Except Stop (ByteArray × Nat)) = .ok (output, count))
        (room : ¬ atMost < state'.output.size + (p.columns + 7) / 8) : output.size ≤ atMost := by
      cases found : next data p isTwo state' pos raw with
      | error fault => rw [found] at is; cases is
      | ok after =>
        rw [found] at is
        exact ih (by rw [size_next found]; omega) is
    rw [Fax.lines] at is
    simp only at is
    split at is
    · cases is; exact few
    · split at is
      · split at is
        · split at is
          · cases is
          · cases is; exact few
        · split at is
          · cases found : rawAt data state.pos with
            | error fault => rw [found] at is; cases is
            | ok first =>
              rw [found] at is
              simp only [bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError] at is
              split at is
              · refine ih ?_ is; exact few
              · split at is
                · cases is
                · exact line is (by assumption)
          · simp only [pure, Except.pure, bind, Except.bind] at is
            split at is
            · refine ih ?_ is; exact few
            · split at is
              · cases is
              · exact line is (by assumption)
      · split at is
        · cases is; exact few
        · split at is
          · split at is
            · cases is
            · cases is; exact few
          · split at is
            · split at is
              · cases is
              · exact line is (by assumption)
            · split at is
              · cases is
              · split at is
                · cases is
                · exact line is (by assumption)

/-- spec 070 FR5: whatever the data are, a picture that is given has no more bytes than are allowed, which is `Limits.data` for a stream. -/
theorem decode_within_limit {data : ByteArray} {p : Parameters} {atMost : Nat} {output : ByteArray} {count : Nat}
    (is : decode data p atMost = .ok (output, count)) : output.size ≤ atMost := by
  unfold decode at is
  split at is
  · cases is
  · exact size_lines _ (Nat.zero_le _) is

/-! ## 12. What the bytes of a line are -/

theorem testBit_byte (i : Nat) : (0xFF : Nat).testBit i = decide (i < 8) := Nat.testBit_two_pow_sub_one 8 i

theorem testBit_maskOf (start stop byte : Nat) {i : Nat} (h : i < 8) :
    (maskOf start stop byte).testBit (7 - i) = (decide (start ≤ 8 * byte + i) && decide (8 * byte + i < stop)) := by
  unfold maskOf
  simp only [Nat.testBit_and, testBit_byte, show 7 - i < 8 by omega, decide_true, Bool.and_true]
  congr 1
  · split
    · rw [testBit_byte]; simp; omega
    · rw [Nat.testBit_shiftRight, testBit_byte]; simp; omega
  · split
    · rw [testBit_byte]; simp; omega
    · rw [Nat.testBit_shiftLeft, testBit_byte, Bool.eq_iff_iff]; simp; omega

theorem testBit_toUInt8 (n : Nat) {i : Nat} (h : i < 8) : n.toUInt8.toNat.testBit i = n.testBit i := by
  have : n.toUInt8.toNat = n % 2 ^ 8 := UInt8.toNat_ofNat'
  rw [this, Nat.testBit_mod_two_pow]
  simp [h]

/-- Whether a place is in one of some runs. -/
def Covers (runs : List (Nat × Nat)) (place : Nat) : Prop := ∃ run ∈ runs, run.1 ≤ place ∧ place < run.2

theorem testBit_masks (runs : List (Nat × Nat)) (byte before : Nat) {i : Nat} (h : i < 8) :
    (runs.foldl (fun own (start, stop) => own ||| maskOf start stop byte) before).testBit (7 - i) = true
      ↔ before.testBit (7 - i) = true ∨ Covers runs (8 * byte + i) := by
  induction runs generalizing before with
  | nil => simp [Covers]
  | cons run rest ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, testBit_maskOf _ _ _ h]
    simp only [Covers, List.mem_cons, exists_eq_or_imp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- Runs from the left to the right. -/
def InOrder (runs : List (Nat × Nat)) : Prop := runs.Pairwise fun a b => a.2 ≤ b.1

theorem bits_of_paint (count byte : Nat) (runs : List (Nat × Nat)) (order : InOrder runs) (are : ∀ run ∈ runs, run.1 ≤ run.2) {j i : Nat}
    (inside : j < count) (h : i < 8) :
    ((paint count byte runs)[j]?.getD 0).toNat.testBit (7 - i) = true ↔ Covers runs (8 * (byte + j) + i) := by
  induction count generalizing byte runs j with
  | zero => omega
  | succ count ih =>
    rw [paint]
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
      rw [testBit_toUInt8 _ (by omega), testBit_masks _ _ _ h]
      simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · exact fun ⟨run, is, there⟩ => ⟨run, (List.takeWhile_sublist _).subset is, there⟩
      · intro ⟨run, is, there⟩
        refine ⟨run, ?_, there⟩
        clear ih
        induction runs with
        | nil => exact absurd is List.not_mem_nil
        | cons first rest ih =>
          have ⟨before, order⟩ := List.pairwise_cons.1 order
          have small : first.1 < 8 * byte + 8 := by
            rcases List.mem_cons.1 is with rfl | is
            · omega
            · have := before run is
              have := are first List.mem_cons_self
              omega
          rw [List.takeWhile_cons]
          simp only [small, decide_true, ite_true]
          rcases List.mem_cons.1 is with rfl | is
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih order (fun r there => are r (List.mem_cons_of_mem _ there)) is)
    | succ j =>
      rw [List.getElem?_cons_succ, ih (byte + 1) _ (order.sublist (List.dropWhile_sublist _))
        (fun run is => are run ((List.dropWhile_sublist _).subset is)) (by omega), show byte + 1 + j = byte + (j + 1) by omega]
      constructor
      · exact fun ⟨run, is, there⟩ => ⟨run, (List.dropWhile_sublist _).subset is, there⟩
      · intro ⟨run, is, there⟩
        refine ⟨run, ?_, there⟩
        rw [← List.takeWhile_append_dropWhile (p := fun ((_, stop) : Nat × Nat) => decide (stop ≤ 8 * byte + 8)) (l := runs)] at is
        rcases List.mem_append.1 is with is | is
        · have := List.all_takeWhile (p := fun ((_, stop) : Nat × Nat) => decide (stop ≤ 8 * byte + 8)) (l := runs)
          have := List.all_eq_true.1 this run is
          simp only [decide_eq_true_eq] at this
          omega
        · exact is

/-- Whether an element of a line is black: where the number of changes up to it, itself included, is odd. -/
def isBlackAt (changes : List Nat) (place : Nat) : Bool := changes.countP (· ≤ place) % 2 = 1

theorem blackRuns_spec (columns : Nat) (changes : List Nat) (is : IsLine columns changes) :
    InOrder (blackRuns columns changes)
      ∧ (∀ run ∈ blackRuns columns changes, run.1 ≤ run.2 ∧ run.2 ≤ columns ∧ ∀ least, (∀ c ∈ changes, least ≤ c) → least ≤ run.1)
      ∧ ∀ place < columns, Covers (blackRuns columns changes) place ↔ isBlackAt changes place = true := by
  induction changes using blackRuns.induct with
  | case1 start stop rest ih =>
    obtain ⟨sorted, inside⟩ := is
    have ⟨first, sorted⟩ := List.pairwise_cons.1 sorted
    have ⟨second, sorted⟩ := List.pairwise_cons.1 sorted
    obtain ⟨order, runs, covers⟩ := ih ⟨sorted, fun c is => inside c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ is))⟩
    have := first stop List.mem_cons_self
    have := inside stop (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [blackRuns]
    refine ⟨List.pairwise_cons.2 ⟨fun run is => ?_, order⟩, fun run is => ?_, fun place small => ?_⟩
    · have ⟨_, _, least⟩ := runs run is
      have := least stop fun c is => Nat.le_of_lt (second c is)
      omega
    · rcases List.mem_cons.1 is with rfl | is
      · exact ⟨by omega, by omega, fun least all => all _ List.mem_cons_self⟩
      · have ⟨a, b, least⟩ := runs run is
        exact ⟨a, b, fun l all => least l fun c is => all c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ is))⟩
    · have covers := covers place small
      simp only [Covers, List.mem_cons, exists_eq_or_imp] at covers ⊢
      rw [covers]
      simp only [isBlackAt, List.countP_cons, decide_eq_true_eq]
      by_cases left : place < stop
      · have none : rest.countP (· ≤ place) = 0 := List.countP_eq_zero.2 fun c is => by have := second c is; simp; omega
        rw [none]
        by_cases there : start ≤ place <;> simp [there, left, show ¬ stop ≤ place by omega]
      · simp only [show stop ≤ place by omega, show start ≤ place by omega, ite_true]
        omega
  | case2 start =>
    have := is.2 start List.mem_cons_self
    refine ⟨List.pairwise_singleton _ _, fun run there => ?_, fun place small => ?_⟩
    · rw [blackRuns, List.mem_singleton] at there
      subst there
      exact ⟨Nat.le_of_lt this, Nat.le_refl _, fun least all => all _ List.mem_cons_self⟩
    · simp only [blackRuns, Covers, List.mem_singleton, exists_eq_left, isBlackAt, List.countP_cons, List.countP_nil, decide_eq_true_eq]
      by_cases there : start ≤ place <;> simp [there, small]
  | case3 => exact ⟨.nil, by simp [blackRuns], by simp [blackRuns, Covers, isBlackAt]⟩

theorem testBit_not (c : UInt8) {i : Nat} (h : i < 8) : (~~~c).toNat.testBit i = !c.toNat.testBit i := by
  have := UInt8.toNat_lt c
  rw [UInt8.toNat_not, show UInt8.size - 1 - c.toNat = 2 ^ 8 - (c.toNat + 1) by simp only [UInt8.size]; omega, Nat.testBit_two_pow_sub_succ this]
  simp [h]

theorem bitAt_of_list (row : List UInt8) (place : Nat) : bitAt ⟨row.toArray⟩ place = (row[place / 8]?.getD 0).toNat.testBit (7 - place % 8) := by
  unfold bitAt
  congr 3
  by_cases inside : place / 8 < row.length
  · rw [getElem?_pos (⟨row.toArray⟩ : ByteArray) _ (by simpa [ByteArray.size] using inside), List.getElem?_eq_getElem inside]
    exact congrArg some (List.getElem_toArray _)
  · rw [getElem?_neg (⟨row.toArray⟩ : ByteArray) _ (by simpa [ByteArray.size] using inside), List.getElem?_eq_none (by omega)]

/-- spec 070 FR5: each element of a line is one bit of its bytes, 1 for black where `BlackIs1` says so and 0 for black otherwise, and the bits
behind the last element are 0. -/
theorem bitAt_bytesOf (p : Parameters) {changes : List Nat} (is : IsLine p.columns changes) (place : Nat) :
    bitAt (bytesOf p changes.toArray) place = (decide (place < p.columns) && (isBlackAt changes place == p.blackIs1)) := by
  obtain ⟨order, runs, covers⟩ := blackRuns_spec p.columns changes is
  have split : 8 * (place / 8) + place % 8 = place := by omega
  have small : place % 8 < 8 := by omega
  by_cases there : place / 8 < (p.columns + 7) / 8
  · have paints := bits_of_paint ((p.columns + 7) / 8) 0 _ order (fun run is => (runs run is).1) there small
    rw [Nat.zero_add, split] at paints
    have black : (((paint ((p.columns + 7) / 8) 0 (blackRuns p.columns changes))[place / 8]?.getD 0).toNat.testBit (7 - place % 8))
        = (decide (place < p.columns) && isBlackAt changes place) := by
      rw [Bool.eq_iff_iff, paints]
      by_cases inside : place < p.columns
      · simp [covers place inside, inside]
      · simp only [inside, decide_false, Bool.false_and, Bool.false_eq_true, iff_false]
        intro ⟨run, is, there⟩
        have := (runs run is).2.1
        omega
    unfold bytesOf
    cases way : p.blackIs1 with
    | true => simp only [ite_true]; rw [bitAt_of_list, black]; simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [bitAt_of_list]
      rw [List.getElem?_eq_getElem (by rw [length_paint]; exact there), Option.getD_some] at black
      rw [List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem (by rw [length_paint]; exact there)]
      simp only [Option.map_some, Option.getD_some, Nat.zero_add]
      rw [UInt8.toNat_and, Nat.testBit_and, testBit_toUInt8 _ (by omega), testBit_maskOf _ _ _ small, testBit_not _ (by omega), black, split]
      by_cases inside : place < p.columns <;> simp [inside]
  · have : ¬ place < p.columns := by omega
    have out : ¬ place / 8 < (bytesOf p changes.toArray).size := by rw [size_bytesOf]; exact there
    unfold bitAt
    rw [getElem?_neg (bytesOf p changes.toArray) (place / 8) out]
    simp [this]

/-- Bytes are the same where their bits are. -/
theorem eq_of_bits {a b : ByteArray} (size : a.size = b.size) (same : ∀ place < 8 * a.size, bitAt a place = bitAt b place) : a = b := by
  apply ByteArray.ext
  apply Array.ext size
  intro i inside inside'
  change i < a.size at inside
  change i < b.size at inside'
  apply UInt8.toNat_inj.1
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases few : j < 8
  · have := same (8 * i + (7 - j)) (by omega)
    unfold bitAt at this
    rw [show (8 * i + (7 - j)) / 8 = i by omega, show 7 - (8 * i + (7 - j)) % 8 = j by omega, getElem?_pos a i inside,
      getElem?_pos b i inside'] at this
    exact this
  · have high (c : UInt8) : c.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt c) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [high, high]

/-- A line with the other value for each of its elements. The bits behind the last one stay 0. -/
def invert (columns : Nat) (row : ByteArray) : ByteArray :=
  ⟨(row.data.toList.zipIdx.map fun (own, byte) => (maskOf 0 columns byte).toUInt8 &&& ~~~own).toArray⟩

theorem size_invert (columns : Nat) (row : ByteArray) : (invert columns row).size = row.size := by
  change Array.size _ = _
  rw [List.size_toArray, List.length_map, List.length_zipIdx, Array.length_toList]
  rfl

theorem bitAt_invert (columns : Nat) (row : ByteArray) {place : Nat} (inside : place < 8 * row.size) :
    bitAt (invert columns row) place = (decide (place < columns) && !bitAt row place) := by
  have there : place / 8 < row.data.toList.length := by rw [Array.length_toList]; exact (by omega : place / 8 < row.size)
  have split : 8 * (place / 8) + place % 8 = place := by omega
  have own : bitAt row place = (row.data.toList[place / 8]).toNat.testBit (7 - place % 8) := by
    have := bitAt_of_list row.data.toList place
    rw [List.getElem?_eq_getElem there, Option.getD_some] at this
    exact this
  rw [own, invert, bitAt_of_list, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem there]
  simp only [Option.map_some, Option.getD_some, Nat.zero_add]
  rw [UInt8.toNat_and, Nat.testBit_and, testBit_toUInt8 _ (by omega), testBit_maskOf _ _ _ (by omega), testBit_not _ (by omega), split,
    decide_eq_true (Nat.zero_le _), Bool.true_and]

/-- spec 070 FR5: the two values of `BlackIs1` give lines that are the inverse of each other. -/
theorem invert_bytesOf (p : Parameters) {changes : List Nat} (is : IsLine p.columns changes) :
    invert p.columns (bytesOf p changes.toArray) = bytesOf { p with blackIs1 := !p.blackIs1 } changes.toArray := by
  apply eq_of_bits
  · rw [size_invert, size_bytesOf, size_bytesOf]
  · intro place inside
    rw [size_invert] at inside
    rw [bitAt_invert _ _ inside, bitAt_bytesOf p is, bitAt_bytesOf { p with blackIs1 := !p.blackIs1 } is]
    cases isBlackAt changes place <;> cases p.blackIs1 <;> simp

/-- Twice the inverse is the line itself, for no bit behind its last element is 1. -/
theorem invert_invert (p : Parameters) {changes : List Nat} (is : IsLine p.columns changes) :
    invert p.columns (invert p.columns (bytesOf p changes.toArray)) = bytesOf p changes.toArray := by
  rw [invert_bytesOf p is]
  have := invert_bytesOf { p with blackIs1 := !p.blackIs1 } is
  simp only [Bool.not_not] at this
  exact this

/-! ## 13. What the filter gives for a picture -/

theorem bitAt_append_left (a b : ByteArray) {place : Nat} (inside : place < 8 * a.size) : bitAt (a ++ b) place = bitAt a place := by
  have here : place / 8 < a.size := by omega
  unfold bitAt
  rw [getElem?_pos a _ here, getElem?_pos (a ++ b) _ (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_left here]

theorem bitAt_append_right (a b : ByteArray) (place : Nat) : bitAt (a ++ b) (8 * a.size + place) = bitAt b place := by
  unfold bitAt
  rw [show (8 * a.size + place) / 8 = a.size + place / 8 by omega, show (8 * a.size + place) % 8 = place % 8 by omega]
  by_cases there : place / 8 < b.size
  · rw [getElem?_pos b _ there, getElem?_pos (a ++ b) _ (by rw [ByteArray.size_append]; omega), ByteArray.getElem_append_right (by omega)]
    simp
  · rw [getElem?_neg b _ there, getElem?_neg (a ++ b) _ (by rw [ByteArray.size_append]; omega)]

/-- The bytes of a picture: those of its lines, one behind the other. -/
def bytesOfAll (p : Parameters) (lines : List (List Nat)) (before : ByteArray := .empty) : ByteArray :=
  lines.foldl (fun output changes => output ++ bytesOf p changes.toArray) before

theorem size_bytesOfAll (p : Parameters) (lines : List (List Nat)) (before : ByteArray) :
    (bytesOfAll p lines before).size = before.size + lines.length * ((p.columns + 7) / 8) := by
  induction lines generalizing before with
  | nil => simp [bytesOfAll]
  | cons changes lines ih =>
    have := ih (before ++ bytesOf p changes.toArray)
    rw [ByteArray.size_append, size_bytesOf] at this
    rw [List.length_cons, Nat.succ_mul]
    refine Eq.trans this ?_
    omega

theorem bitAt_before (p : Parameters) (lines : List (List Nat)) (before : ByteArray) {place : Nat} (inside : place < 8 * before.size) :
    bitAt (bytesOfAll p lines before) place = bitAt before place := by
  induction lines generalizing before with
  | nil => rfl
  | cons changes lines ih =>
    refine Eq.trans (ih (before ++ bytesOf p changes.toArray) (by rw [ByteArray.size_append]; omega)) ?_
    exact bitAt_append_left _ _ inside

theorem bitAt_bytesOfAll (p : Parameters) (lines : List (List Nat)) (before : ByteArray) {row : Nat} (there : row < lines.length)
    {place : Nat} (inside : place < p.columns) :
    bitAt (bytesOfAll p lines before) (8 * (before.size + row * ((p.columns + 7) / 8)) + place) = bitAt (bytesOf p lines[row].toArray) place := by
  induction lines generalizing before row with
  | nil => exact absurd there (Nat.not_lt_zero _)
  | cons changes lines ih =>
    change bitAt (bytesOfAll p lines (before ++ bytesOf p changes.toArray)) _ = _
    cases row with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, bitAt_before _ _ _ (by rw [ByteArray.size_append, size_bytesOf]; omega), bitAt_append_right]
      rfl
    | succ row =>
      have := ih (before ++ bytesOf p changes.toArray) (row := row) (by simpa using there)
      rw [ByteArray.size_append, size_bytesOf] at this
      rw [show before.size + (row + 1) * ((p.columns + 7) / 8) = before.size + (p.columns + 7) / 8 + row * ((p.columns + 7) / 8) by
        rw [Nat.succ_mul]; omega, this]
      rfl

/-- spec 070 FR5, FR22: `decode` undoes `Encode.picture`, with the filling that it has by itself. For each
way of coding (Group 3 by one line or by two, and Group 4), with and without ends of lines, with and without the end of the picture, and with
lines that begin with new bytes, the decoder gives back what was encoded, and it has read all of it. -/
theorem decode_encode (p : Parameters) (lines : List (List Nat)) (atMost : Nat) (some : 0 < p.columns)
    (are : ∀ changes ∈ lines, IsLine p.columns changes)
    (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = lines.length) (room : lines.length * ((p.columns + 7) / 8) ≤ atMost) :
    decode (Encode.picture p lines) p atMost = .ok (bytesOfAll p lines, (Encode.picture p lines).size) :=
  decode_picture p lines _ atMost some are (fun _ _ is => by simp [is]) rows room

/-- spec 070 FR5, FR22: Group 4, whatever the other parameters are. -/
theorem decode_encode_group4 (p : Parameters) (_four : p.k < 0) (lines : List (List Nat)) (atMost : Nat) (some : 0 < p.columns)
    (are : ∀ changes ∈ lines, IsLine p.columns changes) (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = lines.length)
    (room : lines.length * ((p.columns + 7) / 8) ≤ atMost) :
    decode (Encode.picture p lines) p atMost = .ok (bytesOfAll p lines, (Encode.picture p lines).size) :=
  decode_encode p lines atMost some are rows room

/-- spec 070 FR5, FR22: each element comes back. In what the decoder gives, the bit of an element of a line is 1 where the element is black and
`BlackIs1` holds, or where neither is so. -/
theorem elements_come_back (p : Parameters) (lines : List (List Nat)) (atMost : Nat) (some : 0 < p.columns)
    (are : ∀ changes ∈ lines, IsLine p.columns changes)
    (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = lines.length) (room : lines.length * ((p.columns + 7) / 8) ≤ atMost) :
    ∃ output, decode (Encode.picture p lines) p atMost = .ok (output, (Encode.picture p lines).size)
      ∧ output.size = lines.length * ((p.columns + 7) / 8)
      ∧ ∀ row, (there : row < lines.length) → ∀ place < p.columns,
          bitAt output (8 * (row * ((p.columns + 7) / 8)) + place) = (isBlackAt lines[row] place == p.blackIs1) := by
  refine ⟨_, decode_encode p lines atMost some are rows room, ?_, fun row there place inside => ?_⟩
  · rw [size_bytesOfAll]
    exact Nat.zero_add _
  · have := bitAt_bytesOfAll p lines .empty there inside
    rw [show (ByteArray.empty).size = 0 from rfl, Nat.zero_add] at this
    rw [this, bitAt_bytesOf p (are _ (List.getElem_mem there))]
    simp [inside]

/-- spec 070 FR5: `BlackIs1` changes nothing but the value of each element. The same data give as many bytes with either value of it, and each
element is the other bit. -/
theorem polarity (p : Parameters) (lines : List (List Nat)) (atMost : Nat) (some : 0 < p.columns)
    (are : ∀ changes ∈ lines, IsLine p.columns changes)
    (rows : p.endOfBlock = true ∨ p.rows = 0 ∨ p.rows = lines.length) (room : lines.length * ((p.columns + 7) / 8) ≤ atMost) :
    ∃ a b, decode (Encode.picture p lines) p atMost = .ok (a, (Encode.picture p lines).size)
      ∧ decode (Encode.picture p lines) { p with blackIs1 := !p.blackIs1 } atMost = .ok (b, (Encode.picture p lines).size) ∧ a.size = b.size
      ∧ ∀ row < lines.length, ∀ place < p.columns,
          bitAt b (8 * (row * ((p.columns + 7) / 8)) + place) = !bitAt a (8 * (row * ((p.columns + 7) / 8)) + place) := by
  obtain ⟨a, isA, sizeA, bitsA⟩ := elements_come_back p lines atMost some are rows room
  obtain ⟨b, isB, sizeB, bitsB⟩ := elements_come_back { p with blackIs1 := !p.blackIs1 } lines atMost some are rows room
  refine ⟨a, b, isA, isB, sizeA.trans sizeB.symm, fun row there place inside => ?_⟩
  rw [bitsA row there place inside]
  refine (bitsB row there place inside).trans ?_
  cases isBlackAt lines[row] place <;> cases p.blackIs1 <;> rfl

/-! ## 14. The parts by themselves -/

/-- spec 070 FR5, FR22: of some words that the writer has written, the reader finds each at its place. -/
theorem word_is_read (before behind : List (Nat × Nat)) (word : Nat × Nat) (fit : ∀ own ∈ before ++ word :: behind, Fits own) (few : word.1 ≤ 16) :
    peek (Encode.aligned 0 ((before ++ word :: behind).foldl Encode.add {})).output (bitsOfAll before).length word.1 = word.2 := by
  obtain ⟨count, _, rest⟩ := rest_aligned (wrote_all wrote_nothing (before ++ word :: behind) fit)
  rw [List.nil_append, bitsOfAll_append, bitsOfAll_cons, List.append_assoc, List.append_assoc] at rest
  have := peek_word rest.behind (fit word (by simp)) (Nat.le_refl _) few
  simpa using this

/-- spec 070 FR5, FR22: `run` undoes `Encode.run`, for either color and for a run of any length. -/
theorem run_encode (isBlack : Bool) (length atMost : Nat) (few : length ≤ atMost) :
    run (Encode.aligned 0 (Encode.run isBlack length {})).output isBlack atMost
        (8 * (Encode.aligned 0 (Encode.run isBlack length {})).output.size) 0 0 false
      = .ok (some length, (bitsOfAll (runCode isBlack length)).length) := by
  rw [encode_run]
  obtain ⟨count, _, rest⟩ := rest_aligned
    (wrote_all wrote_nothing (runCode isBlack length) fun word is => (lineWords_fit word (runCode_mem _ _ word is)).1)
  have := run_in_line isBlack length rest few
  rwa [Nat.zero_add] at this

/-- spec 070 FR5, FR22: `line` undoes `Encode.one`. -/
theorem line_encode_one (columns : Nat) (some : 0 < columns) (goesOn : Bool) (changes : List Nat) (is : IsLine columns changes) :
    let data := (Encode.aligned 0 (Encode.one columns changes {})).output
    line data columns false goesOn #[] (16 * data.size + 16) 0 (-1) 0 #[] none
      = .ok (changes.toArray, (bitsOfAll (lineCode columns true [] changes)).length, none) := by
  intro data
  obtain ⟨count, _, rest⟩ := rest_aligned (wrote_line wrote_nothing columns true [] changes)
  have := line_comes_back some goesOn true ⟨.nil, by simp⟩ is rest
  rwa [Nat.zero_add] at this

/-- spec 070 FR5, FR22: `line` undoes `Encode.two`, below any line. -/
theorem line_encode_two (columns : Nat) (some : 0 < columns) (goesOn : Bool) (above changes : List Nat) (isAbove : IsLine columns above)
    (is : IsLine columns changes) :
    let data := (Encode.aligned 0 (Encode.two columns above (2 * columns + 2) (-1) false changes {})).output
    line data columns true goesOn above.toArray (16 * data.size + 16) 0 (-1) 0 #[] none
      = .ok (changes.toArray, (bitsOfAll (lineCode columns false above changes)).length, none) := by
  intro data
  obtain ⟨count, _, rest⟩ := rest_aligned (wrote_line wrote_nothing columns false above changes)
  have := line_comes_back some goesOn false isAbove is rest
  rwa [Nat.zero_add] at this

end Pdf.Fax.Proof
