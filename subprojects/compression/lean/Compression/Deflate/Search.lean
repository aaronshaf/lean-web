import Compression.Deflate.Compress
import Std.Data.HashMap

/-!
# How a compressor finds what it copies (RFC 1951 §4)

"While it is the intent of this document to define the "deflate" compressed data format without reference to any particular
compression algorithm, the format is related to the compressed formats produced by LZ77 (Lempel-Ziv 1977, see reference [2]
below); since many variations of LZ77 are patented, it is strongly recommended that the implementor of a compressor follow the
general algorithm presented here, which is known not to be patented per se. The material in this section is not part of the
definition of the specification per se, and a compressor need not follow it in order to be compliant" (§4).

Here is that algorithm, with the parameters that the text names: `search` splits an input into literal bytes and copies as
§4 describes it, `compress` writes them with the fixed codes, and `searched_streams_decode` says that the stream decodes to the
input. What it writes does not have to be what an engine writes: that is spec 062 FR17's.
-/

namespace Compression.Deflate

/-- "Run-time parameters also control this "lazy match" procedure" (§4). -/
structure Effort where
  /-- "To avoid a worst-case situation, very long hash chains are arbitrarily truncated at a certain length, determined by a
  run-time parameter" (§4): how many strings of a chain are compared. -/
  chain : Nat
  /-- A match that is at least so long is taken without a second search. Without lazy matching it is 0. -/
  lazy : Nat
  /-- After a match that is at least so long, a quarter of the strings is compared: "In the normal case, if the current match is "long
  enough", the compressor reduces the search for a longer match, thus speeding up the process." "If compression ratio is most important,
  the compressor attempts a complete second search regardless of the length of the first match" (§4): then this and `lazy` are above the
  longest one. The text does not say by how much the search is reduced. -/
  good : Nat
  /-- "If speed is most important, the compressor inserts new strings in the hash table only when no match was found, or when the
  match is not "too long". This degrades the compression ratio but saves time since there are both fewer insertions and fewer
  searches" (§4): the longest match whose strings are inserted. -/
  insert : Nat
deriving Repr, DecidableEq

/-- "The compressor uses a chained hash table to find duplicated strings, using a hash function that operates on 3-byte
sequences" (§4). The hash here is the three bytes themselves, so no other bytes have the same one. "The hash chains are singly
linked. There are no deletions from the hash chains; the algorithm simply discards matches that are too old" (§4): a chain is the
list of the places where the string begins, the most recent one first. -/
abbrev Chains := Std.HashMap Nat (List Nat)

/-- The three bytes from a place on, if there are so many: "At any given point during compression, let XYZ be the next 3 input bytes
to be examined (not necessarily all different, of course)" (§4). -/
def three? (input : ByteArray) (at_ : Nat) : Option Nat :=
  if at_ + 3 ≤ input.size then some (bytesFrom input at_ 3) else none

/-- The chains with the string at a place. -/
def Chains.with (chains : Chains) (input : ByteArray) (at_ : Nat) : Chains :=
  match three? input at_ with
  | some xyz => chains.insert xyz (at_ :: chains.getD xyz [])
  | none => chains

/-- How many bytes from two places on are the same, up to `most`. -/
def sameFor (input : ByteArray) (a b : Nat) : (most : Nat) → Nat
  | 0 => 0
  | most + 1 => if a < input.size ∧ b < input.size then
      if input[a]! = input[b]! then sameFor input (a + 1) (b + 1) most + 1 else 0
    else 0

/-- The longest match among so many strings of a chain: "If the hash chain is not empty, indicating that the sequence XYZ (or, if we
are unlucky, some other 3 bytes with the same hash function value) has occurred recently, the compressor compares all strings on
the XYZ hash chain with the actual input data sequence starting at the current point, and selects the longest match. The compressor searches the hash chains starting
with the most recent strings, to favor small distances and thus take advantage of the Huffman encoding" (§4). It is a length and a
distance, and one that is as long but farther away is not taken. -/
def longest (reaches : (length distance : Nat) → Bool) (input : ByteArray) (at_ : Nat) :
    (left : Nat) → (chain : List Nat) → (best : Option (Nat × Nat)) → Option (Nat × Nat)
  | 0, _, best => best
  | _ + 1, [], best => best
  | left + 1, place :: chain, best =>
    let length := sameFor input place at_ 258
    let best := if place < at_ ∧ 3 ≤ length ∧ at_ - place ≤ 32768 ∧ reaches length (at_ - place) = true ∧
        (best.map (·.1)).getD 0 < length then some (length, at_ - place) else best
    longest reaches input at_ left chain best

/-- The match at a place, if there is one: "First, the compressor examines the hash chain for XYZ. If the chain is empty, the
compressor simply writes out X as a literal byte and advances one byte in the input" (§4). -/
def matchAt (reaches : (length distance : Nat) → Bool) (effort : Effort) (input : ByteArray) (chains : Chains) (at_ : Nat) :
    Option (Nat × Nat) :=
  match three? input at_ with
  | some xyz => longest reaches input at_ effort.chain (chains.getD xyz []) none
  | none => none

/-- Puts the strings at `count` places into the chains. -/
def Chains.withAll (input : ByteArray) : (count at_ : Nat) → Chains → Chains
  | 0, _, chains => chains
  | count + 1, at_, chains => Chains.withAll input count (at_ + 1) (chains.with input at_)

/-- Splits what is left of an input into literal bytes and copies. "To improve overall compression, the compressor optionally defers
the selection of matches ("lazy matching"): after a match of length N has been found, the compressor searches for a longer match starting at the next input byte. If it finds a longer match, it truncates the previous match to a
length of one (thus producing a single literal byte) and then emits the longer match. Otherwise, it emits the original match, and,
as described above, advances N bytes before continuing" (§4). `fuel` is as many steps as there are bytes left. -/
def search (reaches : (length distance : Nat) → Bool) (effort : Effort) (input : ByteArray) :
    (fuel at_ : Nat) → Chains → List Symbol
  | 0, _, _ => []
  | fuel + 1, at_, chains =>
    if input.size ≤ at_ then []
    else
      let literal := Symbol.literal input[at_]!
      match matchAt reaches effort input chains at_ with
      | none => literal :: search reaches effort input fuel (at_ + 1) (chains.with input at_)
      | some (length, distance) =>
        let chains' := chains.with input at_
        let second := if effort.good ≤ length then { effort with chain := effort.chain / 4 } else effort
        let isLonger := length < effort.lazy && match matchAt reaches second input chains' (at_ + 1) with
          | some (next, _) => length < next
          | none => false
        if isLonger then literal :: search reaches effort input fuel (at_ + 1) chains'
        else
          let chains := if length ≤ effort.insert then Chains.withAll input (length - 1) (at_ + 1) chains' else chains'
          .copy length distance :: search reaches effort input fuel (at_ + length) chains

/-! ## Any split decodes to the input -/

/-- A copy that is really in the input. -/
structure IsMatch (reaches : (length distance : Nat) → Bool) (input : ByteArray) (at_ length distance : Nat) : Prop where
  least : 3 ≤ length
  most : length ≤ 258
  near : 0 < distance ∧ distance ≤ 32768 ∧ distance ≤ at_
  reached : reaches length distance = true
  inside : at_ + length ≤ input.size
  same : ∀ i < length, input[at_ + i]! = input[at_ - distance + i]!

theorem sameFor_spec (input : ByteArray) : ∀ (most a b : Nat), sameFor input a b most ≤ most ∧
    (b + sameFor input a b most ≤ input.size ∨ sameFor input a b most = 0) ∧
    ∀ i < sameFor input a b most, input[b + i]! = input[a + i]!
  | 0, _, _ => ⟨Nat.le_refl _, .inr rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | most + 1, a, b => by
    have none : (0 : Nat) ≤ most + 1 ∧ (b + 0 ≤ input.size ∨ 0 = 0) ∧ ∀ i < 0, input[b + i]! = input[a + i]! :=
      ⟨Nat.zero_le _, .inr rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    unfold sameFor
    split
    · next hs =>
      split
      · next h =>
        have ⟨h1, h2, h3⟩ := sameFor_spec input most (a + 1) (b + 1)
        refine ⟨by omega, .inl ?_, fun i hi => ?_⟩
        · rcases h2 with h2 | h2 <;> omega
        · cases i with
          | zero => exact h.symm
          | succ i =>
            have := h3 i (by omega)
            rw [show b + (i + 1) = b + 1 + i by omega, show a + (i + 1) = a + 1 + i by omega]
            exact this
      · exact none
    · exact none

theorem longest_spec {reaches : Nat → Nat → Bool} {input : ByteArray} {at_ : Nat} (left : Nat) (chain : List Nat)
    (best : Option (Nat × Nat)) (h : ∀ l d, best = some (l, d) → IsMatch reaches input at_ l d) :
    ∀ l d, longest reaches input at_ left chain best = some (l, d) → IsMatch reaches input at_ l d := by
  induction left generalizing chain best with
  | zero => exact h
  | succ left ih =>
    cases chain with
    | nil => exact h
    | cons place chain =>
      refine ih chain _ fun l d hb => ?_
      split at hb
      · next hc =>
        cases hb
        have ⟨h1, h2, h3⟩ := sameFor_spec input 258 place at_
        refine ⟨hc.2.1, h1, ⟨by omega, hc.2.2.1, by omega⟩, hc.2.2.2.1, ?_, fun i hi => ?_⟩
        · rcases h2 with h2 | h2
          · exact h2
          · omega
        · rw [h3 i hi, show at_ - (at_ - place) + i = place + i by omega]
      · exact h _ _ hb

theorem matchAt_spec {reaches : Nat → Nat → Bool} {effort : Effort} {input : ByteArray} {chains : Chains} {at_ l d : Nat}
    (h : matchAt reaches effort input chains at_ = some (l, d)) : IsMatch reaches input at_ l d := by
  unfold matchAt at h
  split at h
  · exact longest_spec _ _ none (fun _ _ h => nomatch h) _ _ h
  · cases h

/-- What some symbols add to an output without any history. -/
def addAll : (out : ByteArray) → List Symbol → ByteArray
  | out, [] => out
  | out, s :: ss => addAll ((s.piece .empty out).add out) ss

/-- Symbols that are those of an input from a place on: every copy is a match in it. -/
inductive Splits (reaches : (length distance : Nat) → Bool) (input : ByteArray) : (at_ : Nat) → List Symbol → Prop where
  | nil : Splits reaches input input.size []
  | literal {at_ ss} : at_ < input.size → Splits reaches input (at_ + 1) ss →
    Splits reaches input at_ (.literal input[at_]! :: ss)
  | copy {at_ length distance ss} : IsMatch reaches input at_ length distance → Splits reaches input (at_ + length) ss →
    Splits reaches input at_ (.copy length distance :: ss)

theorem search_splits {reaches : Nat → Nat → Bool} {effort : Effort} {input : ByteArray} (fuel : Nat) :
    ∀ (at_ : Nat) (chains : Chains), at_ ≤ input.size → input.size - at_ ≤ fuel →
      Splits reaches input at_ (search reaches effort input fuel at_ chains) := by
  induction fuel with
  | zero => intro at_ _ h1 h2; rw [show at_ = input.size by omega]; exact .nil
  | succ fuel ih =>
    intro at_ chains ha hf
    unfold search
    split
    · next h => rw [Nat.le_antisymm ha h]; exact .nil
    · next h =>
      have next (chains : Chains) : Splits reaches input (at_ + 1) (search reaches effort input fuel (at_ + 1) chains) :=
        ih (at_ + 1) chains (by omega) (by omega)
      dsimp only
      cases hm : matchAt reaches effort input chains at_ with
      | none => exact .literal (by omega) (next _)
      | some m =>
        obtain ⟨length, distance⟩ := m
        have hm := matchAt_spec hm
        have := hm.least
        have := hm.inside
        dsimp only
        generalize (decide (length < effort.lazy) && _ : Bool) = isLonger
        cases isLonger with
        | true => exact .literal (by omega) (next _)
        | false => exact .copy hm (ih (at_ + length) _ (by omega) (by omega))

/-- One more byte of an input. -/
theorem extract_push {input : ByteArray} {n : Nat} (h : n < input.size) :
    (input.extract 0 n).push input[n]! = input.extract 0 (n + 1) := by
  have one : input.extract n (n + 1) = [input[n]!].toByteArray := by
    refine ByteArray.ext_getElem ?_ fun i hi hi' => ?_
    · rw [ByteArray.size_extract, List.size_toByteArray]; simp only [List.length_singleton]; omega
    · rw [ByteArray.size_extract] at hi
      have : i = 0 := by omega
      subst this
      rw [ByteArray.getElem_extract, List.getElem_toByteArray, getElem!_pos input n h]
      rfl
  rw [← ByteArray.append_toByteArray_singleton, ← one, ByteArray.extract_append_extract, Nat.zero_min, Nat.max_eq_right (by omega)]

/-- A match copies what comes next. -/
theorem copy_extract {input : ByteArray} {distance : Nat} : ∀ (length n : Nat), 0 < distance → distance ≤ n →
    n + length ≤ input.size → (∀ i < length, input[n + i]! = input[n - distance + i]!) →
    copyBack distance length (input.extract 0 n) = input.extract 0 (n + length)
  | 0, _, _, _, _, _ => rfl
  | length + 1, n, h0, hd, hs, same => by
    have size : (input.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
    have byte : (input.extract 0 n)[n - distance]! = input[n]! := by
      rw [getElem!_extract _ (by omega) (by omega), Nat.zero_add]
      exact (same 0 (Nat.succ_pos _)).symm
    rw [copyBack, size, byte, extract_push (by omega), copy_extract length (n + 1) h0 (by omega) (by omega) fun i hi => ?_,
      show n + 1 + length = n + (length + 1) by omega]
    have := same (i + 1) (by omega)
    rw [show n + 1 + i = n + (i + 1) by omega, show n + 1 - distance + i = n - distance + (i + 1) by omega]
    exact this

/-! ## Values and their codes -/

/-- The row of a value: the last one whose first value is not above it. -/
def rowOf (value : Nat) : (rows : List (Nat × Nat)) → (i : Nat) → (found : Option (Nat × Nat × Nat)) → Option (Nat × Nat × Nat)
  | [], _, found => found
  | (base, extra) :: rows, i, found => if base ≤ value then rowOf value rows (i + 1) (some (i, base, extra)) else found

/-- Whether the rows follow each other without a gap from a value on, up to `most`: each has as many values as there are extra
bits, or fewer when the next one begins before. -/
def Fit (most : Nat) : (from_ : Nat) → (rows : List (Nat × Nat)) → Bool
  | from_, [] => most < from_
  | _, (base, extra) :: [] => most < base + 2 ^ extra
  | from_, (base, extra) :: (base', extra') :: rows =>
    base ≤ from_ && base < base' && base' ≤ base + 2 ^ extra && Fit most base' ((base', extra') :: rows)

theorem rowOf_spec {most value : Nat} (hv : value ≤ most) : ∀ (rows : List (Nat × Nat)) (from_ i : Nat)
    (found : Option (Nat × Nat × Nat)), Fit most from_ rows = true → (rows.headD (value + 1, 0)).1 ≤ value →
    ∃ j base extra, rowOf value rows i found = some (i + j, base, extra) ∧ rows[j]? = some (base, extra) ∧ base ≤ value ∧
      value - base < 2 ^ extra ∧ ∀ next ∈ rows[j + 1]?, value < next.1
  | [], _, _, _, _, h => absurd h (Nat.not_succ_le_self _)
  | [(base, extra)], _, i, _, hf, h => by
    have h : base ≤ value := h
    have hf : most < base + 2 ^ extra := of_decide_eq_true hf
    refine ⟨0, base, extra, ?_, rfl, h, by omega, nofun⟩
    unfold rowOf
    rw [ite_eq_left h]
    rfl
  | (base, extra) :: (base', extra') :: rows, from_, i, _, hf, h => by
    have h : base ≤ value := h
    unfold Fit at hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    unfold rowOf
    rw [ite_eq_left h]
    by_cases h' : base' ≤ value
    · obtain ⟨j, b, e, h1, h2, h3, h4, h5⟩ := rowOf_spec hv ((base', extra') :: rows) base' (i + 1) (some (i, base, extra)) hf.2 h'
      exact ⟨j + 1, b, e, by rw [h1]; congr 2; omega, h2, h3, h4, h5⟩
    · refine ⟨0, base, extra, ?_, rfl, h, by omega, fun next hn => by cases hn; exact Nat.lt_of_not_le h'⟩
      unfold rowOf
      rw [ite_eq_right h']
      rfl

/-- "The Extra Bits" of a value: the row of its code, how many bits there are, and what they say (§3.2.5). -/
def codedAs (rows : Array (Nat × Nat)) (value : Nat) : Option (Nat × Nat × Nat) :=
  (rowOf value rows.toList 0 none).map fun (i, base, extra) => (i, extra, value - base)

/-- The bits for a value with extra bits. -/
def codedBits (codes : List (Nat × List Bool)) (rows : Array (Nat × Nat)) (first value : Nat) : List Bool :=
  match codedAs rows value with
  | some (i, extra, more) => (codes.lookup (first + i)).getD [] ++ numberBits extra more
  | none => []

/-- The codes of the fixed codes (§3.2.6). -/
def fixedLiteralCodes : List (Nat × List Bool) := codesOf 15 fixedLiterals
def fixedDistanceCodes : List (Nat × List Bool) := codesOf 15 fixedDistances

/-- The bits for a value of the fixed code for literals and lengths. -/
def fixedLiteralBits (s : Nat) : List Bool := (fixedLiteralCodes.lookup s).getD []

/-- The bits for a symbol in a block with the fixed codes. -/
def fixedBits : Symbol → List Bool
  | .literal b => fixedLiteralBits b.toNat
  | .copy length distance => codedBits fixedLiteralCodes Gen.Deflate.lengths Gen.Deflate.firstLength length ++
      codedBits fixedDistanceCodes Gen.Deflate.distances 0 distance

/-- The stream for an input with one block with the fixed codes, by the algorithm of §4. -/
def compress (input : ByteArray) (effort : Effort := { chain := 32, lazy := 16, good := 8, insert := 258 })
    (reaches : (length distance : Nat) → Bool := fun _ _ => true) : ByteArray :=
  pack (headerOf true 1 ++ (search reaches effort input input.size 0 {}).flatMap fixedBits ++
    fixedLiteralBits Gen.Deflate.endOfBlock)

/-! ## The stream decodes to the input -/

-- What is known of the codes is in lemmas, so that nobody has to compute them again.
attribute [local irreducible] Code.Leads fixedCodes

theorem mem_lookup {α : Type} : {codes : List (Nat × α)} → {s : Nat} → {code : α} → codes.lookup s = some code →
    (s, code) ∈ codes
  | (t, c) :: codes, s, code, h => by
    rw [List.lookup_cons] at h
    split at h
    · next he => cases h; rw [beq_iff_eq.1 he]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (mem_lookup h)

/-- Every value has a code in the fixed codes, and every length and distance a row. -/
theorem fixed_complete : (∀ s < 288, (fixedLiteralCodes.lookup s).isSome) ∧ (∀ s < 32, (fixedDistanceCodes.lookup s).isSome) ∧
    Fit 258 3 Gen.Deflate.lengths.toList = true ∧ Fit 32768 1 Gen.Deflate.distances.toList = true ∧
    Gen.Deflate.lengths.size = 29 ∧ Gen.Deflate.distances.size = 30 := by
  decide +kernel

theorem fixed_literals : Code.ofLengths 15 fixedLiterals = some fixedCodes.literals := by decide +kernel

theorem fixed_distances : Code.ofLengths 15 fixedDistances = some fixedCodes.distances := by decide +kernel

theorem leads_fixed_literal {s : Nat} (h : s < 288) :
    fixedCodes.literals.Leads (fixedLiteralBits s) s := by
  unfold fixedLiteralBits
  obtain ⟨code, hc⟩ := Option.isSome_iff_exists.1 (fixed_complete.1 s h)
  rw [hc]
  exact Code.leads_ofLengths (c := fixedCodes.literals) (most := 15) (lengths := fixedLiterals) fixed_literals (s, code)
    (mem_lookup hc)

theorem leads_fixed_distance {s : Nat} (h : s < 32) :
    fixedCodes.distances.Leads ((fixedDistanceCodes.lookup s).getD []) s := by
  obtain ⟨code, hc⟩ := Option.isSome_iff_exists.1 (fixed_complete.2.1 s h)
  rw [hc]
  exact Code.leads_ofLengths (c := fixedCodes.distances) (most := 15) (lengths := fixedDistances) fixed_distances (s, code)
    (mem_lookup hc)

/-- The bits for a value are its code and the extra bits. -/
theorem coded_bits {c : Code} {codes : List (Nat × List Bool)} {rows : Array (Nat × Nat)} {first value most least : Nat}
    (hc : ∀ i < rows.size, c.Leads ((codes.lookup (first + i)).getD []) (first + i)) (hf : Fit most least rows.toList = true)
    (hv : value ≤ most) (hl : (rows.toList.headD (value + 1, 0)).1 ≤ value) :
    Coded c rows first value (codedBits codes rows first value) := by
  obtain ⟨j, base, extra, h1, h2, h3, h4, h5⟩ := rowOf_spec hv rows.toList least 0 none hf hl
  rw [Array.getElem?_toList] at h2 h5
  have hj := (Array.getElem?_eq_some_iff.1 h2).1
  unfold codedBits codedAs
  rw [h1, Nat.zero_add]
  exact ⟨j, base, extra, _, h2, h3, h4, h5, hc j hj, rfl⟩

/-- The bits of a split, after a text that both sides know: no copy of it reaches there. -/
theorem fixed_encodes {reaches : Nat → Nat → Bool} {history input : ByteArray} {at_ : Nat} {symbols : List Symbol}
    (h : Splits reaches input at_ symbols) :
    EncodesAll fixedCodes reaches history (input.extract 0 at_) symbols (symbols.flatMap fixedBits) input := by
  induction h with
  | nil =>
    have : input.extract 0 input.size = input := ByteArray.extract_zero_size
    rw [this]
    exact .nil
  | @literal at_ ss ha _ ih =>
    rw [List.flatMap_cons]
    refine .cons (.literal (leads_fixed_literal (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) (by decide)))) ?_
    show EncodesAll _ _ _ ((input.extract 0 at_).push _) _ _ _
    rw [extract_push ha]
    exact ih
  | @copy at_ length distance ss hm _ ih =>
    have size : (input.extract 0 at_).size = at_ := by have := hm.inside; rw [ByteArray.size_extract]; omega
    have ⟨_, _, h3, h4, h5, h6⟩ := fixed_complete
    rw [List.flatMap_cons]
    refine .cons (.copy (coded_bits (fun i hi => leads_fixed_literal ?_) h3 hm.most hm.least)
      (coded_bits (fun i hi => ?_) h4 hm.near.2.1 hm.near.1) hm.reached ?_) ?_
    · rw [h5] at hi
      have : Gen.Deflate.firstLength = 257 := rfl
      omega
    · rw [h6] at hi
      exact leads_fixed_distance (by omega)
    · rw [size]; have := hm.near.2.2; omega
    · rw [Symbol.piece_near (by rw [size]; exact hm.near.2.2)]
      show EncodesAll _ _ _ (copyBack distance length _) _ _ _
      rw [copy_extract length at_ hm.near.1 hm.near.2.2 hm.inside hm.same]
      exact ih

/-- One block with the fixed codes, for symbols whose bits are known. -/
theorem one_fixed_block {rules : Rules} {reaches : Nat → Nat → Bool} {input : ByteArray} {symbols : List Symbol}
    {bits code : List Bool} (h : EncodesAll fixedCodes reaches .empty .empty symbols bits input)
    (hc : fixedCodes.literals.Leads code Gen.Deflate.endOfBlock) :
    Compresses rules reaches .empty input (headerOf true 1 ++ bits ++ code) :=
  ⟨[], .empty, _, .nil, .fixed h hc, rfl⟩

theorem ends_fixed : fixedCodes.literals.Leads (fixedLiteralBits Gen.Deflate.endOfBlock) Gen.Deflate.endOfBlock := by
  have h : Gen.Deflate.endOfBlock < 288 := Nat.le_of_ble_eq_true rfl
  generalize Gen.Deflate.endOfBlock = s at h
  exact leads_fixed_literal h

/-- The bits for what the algorithm of §4 finds in an input give all of it, after any text that both sides know. -/
theorem searched_encodes (reaches : Nat → Nat → Bool) (effort : Effort) (history input : ByteArray) :
    EncodesAll fixedCodes reaches history .empty (search reaches effort input input.size 0 {})
      ((search reaches effort input input.size 0 {}).flatMap fixedBits) input := by
  have := fixed_encodes (history := history) (search_splits (reaches := reaches) (effort := effort) (input := input) input.size 0 {}
    (Nat.zero_le _) (Nat.sub_le _ _))
  rwa [ByteArray.extract_same] at this

/-- What the algorithm of §4 finds in an input, in one block with the fixed codes, wherever that begins and whatever both sides know before. -/
theorem searched_block (rules : Rules) (reaches : Nat → Nat → Bool) (effort : Effort) (history input : ByteArray) (pos : Nat) (last : Bool) :
    Block rules reaches history pos .empty last (headerOf last 1 ++ (search reaches effort input input.size 0 {}).flatMap fixedBits ++
      fixedLiteralBits Gen.Deflate.endOfBlock) input :=
  .fixed (searched_encodes reaches effort history input) ends_fixed

/-- spec 062 FR3: what the algorithm of §4 writes is one of the streams that a compressor may write. -/
theorem searched_compresses (rules : Rules) (reaches : Nat → Nat → Bool) (effort : Effort) (input : ByteArray) :
    Compresses rules reaches .empty input (headerOf true 1 ++ (search reaches effort input input.size 0 {}).flatMap fixedBits ++
      fixedLiteralBits Gen.Deflate.endOfBlock) := by
  exact one_fixed_block (searched_encodes reaches effort .empty input) ends_fixed

/-- spec 062 FR3, FR4: with any effort and any limit on what is copied, the stream decodes to the input. -/
theorem searched_streams_decode (rules : Rules) (reaches : Nat → Nat → Bool) (effort : Effort) (input : ByteArray) :
    (formatWithin reaches rules .empty).decode (compress input effort reaches) =
      ⟨input, (compress input effort reaches).size, .done⟩ :=
  compressed_streams_decode_within (searched_compresses rules reaches effort input)

end Compression.Deflate
