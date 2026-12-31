import Crypto.Ber.Decode

/-!
# One encoding of each value

In DER and CER a value has one encoding (X.690, 7.4). So whoever reads one and writes the value again has the octets that were read, which signatures of
certificates rest on.
-/

namespace Crypto.Ber

open Crypto.Asn1

theorem toList_loop (own : ByteArray) (n i : Nat) (r : List UInt8) (h : i + n = own.size) :
    ByteArray.toList.loop own i r = r.reverse ++ own.data.toList.drop i := by
  have length : own.data.toList.length = own.size := rfl
  induction n generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop, ite_eq_right (by omega), List.drop_of_length_le (by omega), List.append_nil]
  | succ n ih =>
    have less : i < own.size := by omega
    rw [ByteArray.toList.loop, ite_eq_left less, ih (i + 1) _ (by omega), List.reverse_cons, List.append_assoc, List.drop_eq_getElem_cons (by omega : i < own.data.toList.length)]
    have : own.get! i = own.data.toList[i] := getElem!_pos own.data i less
    rw [this]
    rfl

theorem toArray_toList (own : ByteArray) : ByteArray.mk own.toList.toArray = own := by
  rw [ByteArray.toList, toList_loop own own.size 0 [] (Nat.zero_add _)]
  rfl

/-- spec 063 FR8: **what is read by DER or CER is written back as the same octets**, for every type and every string of octets. So no two strings are encodings of one
value (X.690, 7.4). -/
theorem write_read {spec : Spec} {rules : Rules} {type : Form} {own : ByteArray} {options : Options} {value : Val} (h : rules.isCanonical = true)
    (read : read? spec rules type own options = .ok value) : write spec rules type value options = .ok own := by
  simp only [read?, h, ite_true, bind, Except.bind, pure, Except.pure] at read
  split at read
  · contradiction
  split at read
  · contradiction
  split at read
  · contradiction
  split at read
  · contradiction
  rename_i made again
  split at read
  · contradiction
  rename_i same
  have same : made.write = own.toList := by simpa using same
  cases read
  simp only [write, bind, Except.bind, pure, Except.pure, again, same, toArray_toList]

/-- No two strings of octets are read as one value. -/
theorem read_injective {spec : Spec} {rules : Rules} {type : Form} {a b : ByteArray} {options : Options} {value : Val} (h : rules.isCanonical = true)
    (one : read? spec rules type a options = .ok value) (two : read? spec rules type b options = .ok value) : a = b :=
  Except.ok.inj ((write_read h one).symm.trans (write_read h two))

end Crypto.Ber
