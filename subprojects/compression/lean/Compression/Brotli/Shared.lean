import Compression.Brotli.Dictionary
import Compression.Gen.Brotli.Contexts
import Compression.Gen.Brotli.Shared

/-!
# Shared dictionaries (RFC 9841 §3)

"Shared brotli extends brotli [RFC7932] with support for shared dictionaries, a larger LZ77 window, and a framing format" (§2).

"A shared dictionary is a piece of data shared by a compressor and decompressor. The compressor can take advantage of the
dictionary context to encode the input in a more compact manner. The compressor and the decompressor must use exactly the same
dictionary. A shared dictionary is specially useful to compress short input sequences" (§3): `Shared` is a parameter of the decoder
and of what a compressor may write (`Compresses`). `Compression.Brotli.SharedStream` has how one is written down (§5), and
`Compression.Brotli.Container` the framing format (§8).

"A shared brotli dictionary can use two methods of sharing context:" (§3)

* "LZ77 dictionary: The encoder and decoder could refer to a given sequence of bytes. Multiple LZ77 dictionaries can be set" (§3).
* "Custom static dictionary: A word list with transforms. The encoder and decoder will replace the static dictionary data with the
  data in the shared dictionary. The original static dictionary is described in Section 8 in [RFC7932]. The original data from
  Appendices A and B of [RFC7932] will be replaced. In addition, it is possible to dynamically switch this dictionary based on the
  data compression context and/or include a reference to the original dictionary in the custom dictionary" (§3).
-/

namespace Compression.Brotli

/-! ## Transform operations (§3.1.1) -/

/-- "An ADDEND is defined as the result of limited sign extension of a 16-bit unsigned PARAMETER: At first, the PARAMETER is
zero-extended to 32 bits. After this, 0xFF0000 is added if the resulting value is greater or equal than 0x8000" (§3.1.1). -/
def addend (parameter : Nat) : Nat :=
  if Gen.Brotli.Shared.signedFrom ≤ parameter then parameter + Gen.Brotli.Shared.signExtension else parameter

/-- The bits of a number that belong into some fields for the "s" bits, the last one of which has its lowest bits, one field after
the other: "with the MSBs coming from the earliest byte" (§3.1.1). -/
def splitScalar : (widths : List Nat) → (value : Nat) → List Nat
  | [], _ => []
  | width :: widths, value => value >>> widths.sum % 2 ^ width :: splitScalar widths value

/-- The bytes with another number in their "s" bits: "The lowest bits from SHIFTED are written back into the corresponding "s"
bits. The "0", "1", and "X" bits remain unchanged" (§3.1.1). -/
def writeScalar (widths : List Nat) (bytes : List UInt8) (value : Nat) : List UInt8 :=
  (widths.zip (bytes.zip (splitScalar widths value))).map fun (width, b, s) => (b.toNat >>> width <<< width + s).toUInt8

/-- "Given the input bytes matching the SCALAR encoding pattern, the SCALAR value is obtained by concatenation of the "s" bits, with
the MSBs coming from the earliest byte. The "X" bits could have arbitrary value" (§3.1.1). -/
def readScalar (widths : List Nat) (bytes : List UInt8) : Nat :=
  (widths.zip bytes).foldl (fun value (width, b) => value <<< width + b.toNat % 2 ^ width) 0

/-- "ShiftFirst and ShiftAll transform specifically encoded SCALARs. A SCALAR is a 7-, 11-, 16-, or 21-bit unsigned integer encoded
with 1, 2, 3, or 4 bytes, respectively" (§3.1.1). The pattern that a byte begins: how many "s" bits each of its bytes has. The
bits before them in the first byte tell it. -/
def scalarOf? (b : UInt8) : Option (List Nat) :=
  Gen.Brotli.Shared.scalars.findSome? fun (value, widths) =>
    if b.toNat >>> widths.headD 0 = value then some widths else none

/-- One step of ShiftAll: what is transformed of the word, and what is left of it, which is all that ShiftFirst does. "If the next
untransformed byte matches the first byte of the 7-, 11-, 16-, or 21-bit SCALAR pattern, then: If the untransformed part of the
word is not long enough to match the whole SCALAR pattern, then the whole word is marked as transformed. Otherwise, let SHIFTED be
the sum of the ADDEND and the encoded SCALAR." "Next, 1, 2, 3, or 4 untransformed bytes are marked as transformed according to the
SCALAR pattern length. Otherwise, the next untransformed byte is marked as transformed" (§3.1.1). -/
def shiftStep (parameter : Nat) : (word : List UInt8) → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: word => match scalarOf? b with
    | none => ([b], word)
    | some widths =>
      if (b :: word).length < widths.length then (b :: word, [])
      else
        let own := (b :: word).take widths.length
        (writeScalar widths own (readScalar widths own + addend parameter), (b :: word).drop widths.length)

/-- "ShiftAll starts at the beginning of the word and repetitively applies the following transformation until the whole word is
transformed:" (§3.1.1) `shiftStep`, which takes a byte at least, so as many steps as the word has bytes are enough. -/
def shiftAll (parameter : Nat) : (steps : Nat) → (word : List UInt8) → List UInt8
  | 0, word => word
  | steps + 1, word =>
    let (done, rest) := shiftStep parameter word
    if rest = [] then done else done ++ shiftAll parameter steps rest

/-- "ShiftFirst applies the same transformation as ShiftAll, but does not iterate" (§3.1.1). -/
def shiftFirst (parameter : Nat) (word : List UInt8) : List UInt8 :=
  let (done, rest) := shiftStep parameter word
  done ++ rest

/-- What an operation does to a word, by its "numerical ID, which is listed in the table below" (§3.1.1). "Operations 0 to 20 are
specified in Section 8 of [RFC7932]" (§3.1.1): `elementary` has them. -/
def operate (id parameter : Nat) (word : List UInt8) : List UInt8 :=
  if id = Gen.Brotli.Shared.ShiftFirst then shiftFirst parameter word
  else if id = Gen.Brotli.Shared.ShiftAll then shiftAll parameter word.length word
  else elementary (Gen.Brotli.Shared.operations[id]?.getD 0) word

/-! ## Word lists and transform lists (§3.1) -/

/-- A list of words. -/
inductive Words where
  /-- That of RFC 7932. -/
  | builtIn
  /-- "If a custom word list is set, then the following behaviors of the decoder defined in [RFC7932] are overridden: Instead of the
  Static Dictionary Data from Appendix A of [RFC7932], one or more word lists from the custom static dictionary
  data are used. Instead of NDBITS at the end of Appendix A of [RFC7932], a custom SIZE_BITS_BY_LENGTH per custom word list is used"
  (§3.1). `sizeBits` is that array, whose first entry is for the length 4. -/
  | custom (sizeBits : Array Nat) (data : ByteArray)
deriving DecidableEq

/-- SIZE_BITS_BY_LENGTH, or NDBITS: "The value represents log2(number of words of this length), with the exception of 0 meaning 0
words of this length" (§5). "The copy length for a static dictionary reference must be between 4 and 31 and may not be a value for
which SIZE_BITS_BY_LENGTH of this dictionary is 0" (§3.1): it is 0 for all other lengths. -/
def Words.bits (w : Words) (length : Nat) : Nat :=
  match w with
  | builtIn => Gen.Brotli.sizeBits[length]?.getD 0
  | custom sizeBits _ => if length < Gen.Brotli.Shared.leastWord then 0 else sizeBits[length - Gen.Brotli.Shared.leastWord]?.getD 0

/-- How many bytes the words of the lengths 4 to `length - 1` have together: "OFFSETS_BY_LENGTH is computed from this as
OFFSETS_BY_LENGTH[i + 1] = OFFSETS_BY_LENGTH[i] + (SIZE_BITS_BY_LENGTH[i] ? (i << SIZE_BITS_BY_LENGTH[i]) : 0)" (§5). -/
def offsetByLength (sizeBits : Array Nat) (length : Nat) : Nat :=
  ((List.range (length - Gen.Brotli.Shared.leastWord)).map fun i =>
    let bits := sizeBits[i]?.getD 0
    if bits = 0 then 0 else (i + Gen.Brotli.Shared.leastWord) <<< bits).sum

/-- The word of a length with a number, "with all the words of shortest length first, then all words of the next length, and so on"
(§5). -/
def Words.get (w : Words) (length index : Nat) : List UInt8 :=
  match w with
  | builtIn => word length index
  | custom sizeBits data =>
    let start := offsetByLength sizeBits length + length * index
    (data.extract start (start + length)).data.toList

/-- A transformation. "A shared dictionary may include custom word transformations to replace those specified in Section 8 and
Appendix B of [RFC7932]. A transform consists of a possible prefix, a transform operation, a parameter (for some operations), and a
possible suffix. In the shared dictionary format, the transform operation is represented by a numerical ID, which is listed in the
table below" (§3.1.1): `Gen.Brotli.Shared.operations`. -/
structure Transform where
  pre : List UInt8
  operation : Nat
  parameter : Nat := 0
  post : List UInt8
deriving DecidableEq

/-- A list of transformations. -/
inductive Transforms where
  /-- That of RFC 7932. -/
  | builtIn
  /-- "If a custom transforms list is set without context dependency, then the following behaviors of the decoder defined in [RFC7932]
  are overridden: The "List of Word Transformations" from Appendix B of [RFC7932] is overridden by one or more lists of custom prefixes,
  suffixes, and transform operations" (§3.1). -/
  | custom (transforms : Array Transform)
deriving DecidableEq

/-- NTRANSFORMS: "The transform_id must be smaller than the number of transforms given in the custom transforms list" (§3.1). -/
def Transforms.count : Transforms → Nat
  | builtIn => Gen.Brotli.transforms.size
  | custom transforms => transforms.size

/-- A word after a transformation: its prefix, what the operation makes of the word, and its suffix. -/
def Transforms.apply (t : Transforms) (transform_id : Nat) (word : List UInt8) : List UInt8 :=
  match t with
  | builtIn => (transform? transform_id word).getD []
  | custom transforms => match transforms[transform_id]? with
    | some t => t.pre ++ operate t.operation t.parameter word ++ t.post
    | none => []

/-! ## Dictionaries (§3.1) -/

/-- "Each dictionary is a combination of a word list and a transform list" (§5). -/
structure Static where
  words : Words := .builtIn
  transforms : Transforms := .builtIn
deriving DecidableEq

/-- How many references a dictionary has for the words of a length: as many as there are words with each transformation. -/
def Static.references (d : Static) (length : Nat) : Nat :=
  if d.words.bits length = 0 then 0 else d.transforms.count <<< d.words.bits length

/-- What a reference stands for: "index = word_id % NWORDS[length]" is the number of the word, and "transform_id = word_id >>
NDBITS[length]" that of the transformation (RFC 7932 §8). -/
def Static.get (d : Static) (length word_id : Nat) : List UInt8 :=
  let bits := d.words.bits length
  d.transforms.apply (word_id >>> bits) (d.words.get length (word_id % 2 ^ bits))

/-- What a compressor and a decompressor share, and a parameter of both: "Unless otherwise indicated below, a compliant decompressor
must be able to accept and decompress any data set that conforms to all the specifications presented here. Additionally, a compliant
compressor must produce data sets that conform to all the specifications presented here" (§1.4). "If no shared dictionary is set, the decoder behaves the same as in [RFC7932] on a
brotli stream. If a shared dictionary is set, then it can set LZ77 dictionaries, override static dictionary words, and/or override
transforms" (§3). -/
structure Shared where
  /-- The LZ77 dictionaries, one after the other, the last of which is next to the output. -/
  bytes : ByteArray := .empty
  /-- The static dictionaries, one at least. "Each next dictionary is used when the distance goes beyond the previous" (§5). -/
  dictionaries : List Static := [{}]
  /-- "If the dictionary is context dependent, it includes a lookup table of 64 word list and transform list combinations" (§3.1):
  the number of the first dictionary for each Context ID. -/
  contexts : Option (Array Nat) := none
deriving DecidableEq

/-- Nothing is shared. -/
def Shared.empty : Shared := {}

/-- An LZ77 dictionary alone. -/
instance : Coe ByteArray Shared := ⟨fun bytes => { bytes }⟩

/-- Some dictionaries that are set together: "Multiple LZ77 dictionaries can be set" (§3), whose bytes stand one after the other, and one of them
at most has static dictionaries of its own (§8.2). -/
def Shared.join (all : List Shared) : Shared :=
  { (all.find? fun s => s.dictionaries ≠ [{}] || s.contexts.isSome).getD .empty with bytes := all.foldl (· ++ ·.bytes) .empty }

/-- How many prefix dictionaries there are among some, each with whether it is serialized: "there can be 1 serialized dictionary and 15 prefix
dictionaries maximum (a serialized dictionary may already contain one of those)" (§8.2). -/
def Shared.prefixes (all : List (Bool × Shared)) : Nat :=
  all.countP fun (isSerialized, shared) => !isSerialized || shared.bytes.size ≠ 0

/-- The dictionaries in the order for a context. "The literal Context ID is used as the index in the lookup tables to select the word
list and transforms to use. If the dictionary is not context dependent, this ID is implicitly 0 instead. If a distance goes beyond
the dictionary for the current ID and multiple word/transform list combinations are defined, then the next dictionary is used in
the following order:" (§3.1)

* "If context dependent: - use the index matching the current context first, and then - use the same order as defined in the shared
  dictionary (excluding the current context) next." (§3.1) "If a CONTEXT_MAP is enabled, then the dictionary matching the context is
  moved to the front in the order for this context" (§5).
* "If not context dependent: - use the same order as defined in the shared dictionary" (§3.1). -/
def Shared.order (s : Shared) (context : Nat) : List Static :=
  match s.contexts with
  | none => s.dictionaries
  | some first =>
    let i := first[context]?.getD 0
    s.dictionaries[i]?.toList ++ s.dictionaries.eraseIdx i

/-- What a reference stands for in some dictionaries, one after the other. -/
def findWord (length : Nat) : (dictionaries : List Static) → (word_id : Nat) → Option (List UInt8)
  | [], _ => none
  | d :: dictionaries, word_id =>
    if word_id < d.references length then some (d.get length word_id)
    else findWord length dictionaries (word_id - d.references length)

/-! ## The laws -/

theorem scalars_have_bytes : ∀ s ∈ Gen.Brotli.Shared.scalars, s.2 ≠ [] := by decide +kernel

theorem scalarOf_ne {b : UInt8} {widths : List Nat} (h : scalarOf? b = some widths) : widths ≠ [] := by
  unfold scalarOf? at h
  obtain ⟨⟨value, own⟩, hm, hs⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hs
  split at hs
  · injection hs with hs
    subst hs
    exact scalars_have_bytes _ hm
  · cases hs

/-- A step takes a byte at least, so that the steps of `shiftAll` do not run out. -/
theorem shiftStep_shorter (parameter : Nat) {word : List UInt8} (h : word ≠ []) :
    (shiftStep parameter word).2.length < word.length := by
  cases word with
  | nil => exact absurd rfl h
  | cons b word =>
    rw [shiftStep.eq_def]
    dsimp only
    split
    · exact Nat.lt_succ_self _
    · next widths hs =>
      have := List.length_pos_iff.2 (scalarOf_ne hs)
      split
      · exact Nat.succ_pos _
      · rw [List.length_drop, List.length_cons]; omega

/-- spec 062 FR2: ShiftAll goes on "until the whole word is transformed" (§3.1.1): as many steps more change nothing. -/
theorem shiftAll_steps (parameter : Nat) (steps : Nat) : ∀ (more : Nat) (word : List UInt8), word.length ≤ steps →
    shiftAll parameter (steps + more) word = shiftAll parameter steps word := by
  induction steps with
  | zero =>
    intro more word h
    have : word = [] := List.length_eq_zero_iff.1 (Nat.le_zero.1 h)
    subst this
    cases more with
    | zero => rfl
    | succ more => rw [Nat.zero_add, shiftAll]; rfl
  | succ steps ih =>
    intro more word h
    rw [show steps + 1 + more = steps + more + 1 by omega, shiftAll, shiftAll]
    dsimp only
    split
    · rfl
    · next hr =>
      have hw : word ≠ [] := by
        intro hw; subst hw; exact hr rfl
      rw [ih more _ (by have := shiftStep_shorter parameter hw; omega)]

/-- spec 062 FR9: without custom dictionaries a reference is one of RFC 7932: a word of the length, transformed, and none when there
are no words of the length or no such transformation. -/
theorem findWord_builtIn (length word_id : Nat) : findWord length [{}] word_id =
    if Gen.Brotli.sizeBits[length]?.getD 0 = 0 then none
    else transform? (word_id >>> Gen.Brotli.sizeBits[length]?.getD 0)
      (word length (word_id % 2 ^ Gen.Brotli.sizeBits[length]?.getD 0)) := by
  show (if word_id < Static.references {} length then some (Static.get {} length word_id) else none) = _
  unfold Static.references Static.get
  show (if word_id < (if Gen.Brotli.sizeBits[length]?.getD 0 = 0 then 0 else
    Gen.Brotli.transforms.size <<< Gen.Brotli.sizeBits[length]?.getD 0) then some ((transform? (word_id >>>
      Gen.Brotli.sizeBits[length]?.getD 0) (word length (word_id % 2 ^ Gen.Brotli.sizeBits[length]?.getD 0))).getD []) else none) = _
  generalize Gen.Brotli.sizeBits[length]?.getD 0 = bits
  by_cases h0 : bits = 0
  · rw [ite_eq_left h0, ite_eq_left h0, ite_eq_right (Nat.not_lt_zero _)]
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hs : word_id < Gen.Brotli.transforms.size <<< bits ↔ word_id >>> bits < Gen.Brotli.transforms.size := by
      rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos bits)]
    by_cases h : word_id >>> bits < Gen.Brotli.transforms.size
    · rw [ite_eq_left (hs.2 h)]
      unfold transform?
      rw [Array.getElem?_eq_getElem h]
      rfl
    · rw [ite_eq_right (fun h' => h (hs.1 h'))]
      unfold transform?
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt h)]

end Compression.Brotli
