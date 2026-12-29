import Compression.Bytes
import Compression.Gen.Brotli.Code
import Compression.Gen.Gzip.Crc32
import Compression.Loops

/-!
# CRC-32 (RFC 1952 §2.3.1, §8)

The cyclic redundancy check of gzip, "computed according to CRC-32 algorithm used in the ISO 3309 standard and in section
8.1.1.6.2 of ITU-T recommendation V.42" (§2.3.1). The code of the text computes it, and it is what runs here
(`Compression.Gen.Gzip.update_crc`). PNG uses it too, and RFC 7932 gives check values of its tables, with another code for the
same function (appendix C). -/

namespace Compression.Crc32

/-- What the inner loop of `make_crc_table` does to a byte. -/
def divide (c : UInt32) : UInt32 :=
  count (fun _ c => if (c &&& 1) ≠ 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1) 8 0 c

/-- "Table of CRCs of all 8-bit messages". It is what `make_crc_table` fills an array with (`table_eq_text`); by that loop the
kernel would take seconds for each check value. -/
def table : Array UInt32 := ((List.range 256).map fun n => divide n.toUInt32).toArray

/-- The inner loop as the code has it. -/
theorem inner_eq (c : UInt32) : (forIn (m := Id) [0:8] c fun _ (c : UInt32) =>
    pure (ForInStep.yield (if (c &&& 1) ≠ 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1))) = divide c :=
  forIn_range 0 8 c fun _ (c : UInt32) => if (c &&& 1) ≠ 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1

/-- What the outer loop does for a byte: to the table, and to the variable of the inner one. -/
def fill (n : Nat) (s : Array UInt32 × UInt32) : Array UInt32 × UInt32 := (s.1.set! n (divide n.toUInt32), divide n.toUInt32)

theorem make_eq (crc_table : Array UInt32) (computed : Nat) :
    (Gen.Gzip.make_crc_table crc_table computed).1 = (count fill 256 0 (crc_table, 0)).1 := by
  -- The code has the choice around the assignment.
  have choice : (fun (_ : Nat) (c : UInt32) => (if (c &&& 1) ≠ 0 then pure (ForInStep.yield ((0xEDB88320 : UInt32) ^^^ (c >>> 1)))
      else pure (ForInStep.yield (c >>> 1)) : Id (ForInStep UInt32))) =
      fun (_ : Nat) (c : UInt32) =>
        pure (ForInStep.yield (if (c &&& 1) ≠ 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1)) := by
    funext _ c
    split <;> rfl
  have rounds : (fun (n : Nat) (s : Array UInt32 × UInt32) => (do
      let c ← forIn (m := Id) [0:8] n.toUInt32 fun _ (c : UInt32) =>
        if (c &&& 1) ≠ 0 then pure (ForInStep.yield ((0xEDB88320 : UInt32) ^^^ (c >>> 1))) else pure (ForInStep.yield (c >>> 1))
      pure (ForInStep.yield (s.1.set! n c, c)) : Id (ForInStep (Array UInt32 × UInt32)))) =
      fun n s => pure (ForInStep.yield (fill n s)) := by
    funext n s
    rw [choice, inner_eq]
    rfl
  have loop := congrArg (fun f => forIn (m := Id) [0:256] (crc_table, (0 : UInt32)) f) rounds
  rw [forIn_range 0 256 (crc_table, (0 : UInt32)) fill] at loop
  unfold Gen.Gzip.make_crc_table
  exact congrArg (fun s : Array UInt32 × UInt32 => s.1) loop

/-- spec 062 FR18: "Make the table for a fast CRC": the code of the text gives this table, from what its variables are at
first. -/
theorem table_eq_text : (Gen.Gzip.make_crc_table Gen.Gzip.crc_table_at_first Gen.Gzip.crc_table_computed_at_first).1 = table := by
  unfold Gen.Gzip.crc_table_at_first
  rw [make_eq]
  apply Array.ext_getElem?
  intro k
  have := count_set! (fun n => divide n.toUInt32) 256 0 (.replicate 256 0) 0 (by simp) k
  rw [show (count fill 256 0 (.replicate 256 0, 0)).1[k]? = _ from this]
  by_cases h : k < 256
  · rw [ite_eq_left (by omega)]
    simp [table, h]
  · rw [ite_eq_right (by omega)]
    simp [table, h]

/-- "Update a running crc with the bytes buf[0..len-1] and return the updated crc. The crc should be initialized to zero. Pre- and
post-conditioning (one's complement) is performed within this function". -/
def update (crc : UInt32) (data : ByteArray) : UInt32 := (Gen.Gzip.update_crc crc data data.size table 1).1

/-- "Return the CRC of the bytes buf[0..len-1]." -/
def of (data : ByteArray) : UInt32 := (Gen.Gzip.crc data data.size table 1).1

/-! ## A check value goes on -/

/-- What one byte does to the remainder. -/
def round (data : ByteArray) (i : Nat) (c : UInt32) : UInt32 :=
  table[((c ^^^ data[i]!.toUInt32) &&& 0xFF).toNat]! ^^^ (c >>> 8)

theorem update_eq (crc : UInt32) (data : ByteArray) :
    update crc data = count (round data) data.size 0 (crc ^^^ 0xFFFFFFFF) ^^^ 0xFFFFFFFF := by
  unfold update Gen.Gzip.update_crc
  exact congrArg (· ^^^ (0xFFFFFFFF : UInt32)) (forIn_range 0 data.size (crc ^^^ 0xFFFFFFFF) (round data))

theorem of_eq (data : ByteArray) : of data = update 0 data := rfl

/-- spec 062 FR18: the check value of two byte strings, one after the other, is that of the first one updated with the second. -/
theorem update_append (crc : UInt32) (a b : ByteArray) : update crc (a ++ b) = update (update crc a) b := by
  rw [update_eq, update_eq _ b, update_eq crc a, UInt32.xor_assoc, UInt32.xor_self, UInt32.xor_zero, ByteArray.size_append,
    count_add, Nat.zero_add,
    count_congr (g := round a) a.size 0 0 _ fun k hk s => by unfold round; rw [Nat.zero_add, getElem!_append_left b hk],
    count_congr (g := round b) b.size a.size 0 _ fun k hk s => by unfold round; rw [Nat.zero_add, getElem!_append_right a hk]]

/-! ## The code of RFC 7932 -/

/-- What one byte does in the code of RFC 7932, appendix C, whose inner loop is that of `make_crc_table`: to the remainder, and to
the variable of the inner loop. -/
def roundOfBrotli (data : ByteArray) (i : Nat) (s : UInt32 × UInt32) : UInt32 × UInt32 :=
  let c := divide ((s.1 ^^^ data[i]!.toUInt32) &&& 0xFF)
  (c ^^^ (s.1 >>> 8), c)

theorem table_eq (n : UInt32) : table[(n &&& 0xFF).toNat]! = divide (n &&& 0xFF) := by
  have all : ∀ k < 256, table[k]! = divide (UInt32.ofNat k) := by decide +kernel
  have small : (n &&& 0xFF).toNat < 256 := by
    rw [UInt32.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [all _ small, UInt32.ofNat_toNat]

theorem brotli_eq (data : ByteArray) :
    Gen.Brotli.CRC32 data data.size = (count (roundOfBrotli data) data.size 0 (0xFFFFFFFF, 0)).1 ^^^ 0xFFFFFFFF := by
  have rounds : (fun (i : Nat) (s : UInt32 × UInt32) => (do
      let c ← forIn (m := Id) [0:8] ((s.1 ^^^ data[i]!.toUInt32) &&& 0xFF) fun _ (c : UInt32) =>
        pure (ForInStep.yield (if (c &&& 1) ≠ 0 then (0xEDB88320 : UInt32) ^^^ (c >>> 1) else c >>> 1))
      pure (ForInStep.yield (c ^^^ (s.1 >>> 8), c)) : Id (ForInStep (UInt32 × UInt32)))) =
      fun i s => pure (ForInStep.yield (roundOfBrotli data i s)) := by
    funext i s
    rw [inner_eq]
    rfl
  have loop := congrArg (fun f => forIn (m := Id) [0:data.size] ((0xFFFFFFFF : UInt32), (0 : UInt32)) f) rounds
  rw [forIn_range 0 data.size ((0xFFFFFFFF : UInt32), (0 : UInt32)) (roundOfBrotli data)] at loop
  unfold Gen.Brotli.CRC32
  exact congrArg (fun s : UInt32 × UInt32 => s.1 ^^^ (0xFFFFFFFF : UInt32)) loop

/-- spec 062 FR18: "we define the CRC-32 check value of a byte sequence with the following C language function" (RFC 7932,
appendix C): it is that of gzip, for every byte string. -/
theorem of_eq_brotli (data : ByteArray) : Gen.Brotli.CRC32 data data.size = of data := by
  have same (left i : Nat) (c d : UInt32) : (count (roundOfBrotli data) left i (c, d)).1 = count (round data) left i c := by
    induction left generalizing i c d with
    | zero => rfl
    | succ left ih =>
      rw [count, count, ih, show round data i c = (roundOfBrotli data i (c, d)).1 by rw [round, table_eq]; rfl]
  rw [brotli_eq, same, of_eq, update_eq, UInt32.zero_xor]

end Compression.Crc32
