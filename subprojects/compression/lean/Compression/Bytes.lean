/-!
# Bytes of byte strings that are put together or taken apart
-/

namespace Compression

theorem getElem!_append_left {a : ByteArray} (b : ByteArray) {i : Nat} (h : i < a.size) : (a ++ b)[i]! = a[i]! := by
  have : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) i this, getElem!_pos a i h, ByteArray.getElem_append_left h]

theorem getElem!_append_right (a : ByteArray) {b : ByteArray} {i : Nat} (h : i < b.size) : (a ++ b)[a.size + i]! = b[i]! := by
  have : a.size + i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [getElem!_pos (a ++ b) _ this, getElem!_pos b i h, ByteArray.getElem_append_right (Nat.le_add_right ..)]
  congr 1
  omega

/-- The same after the last byte too, where both have none. -/
theorem getElem!_append_add (a b : ByteArray) (i : Nat) : (a ++ b)[a.size + i]! = b[i]! := by
  by_cases h : i < b.size
  · exact getElem!_append_right a h
  · rw [getElem!_neg b i h, getElem!_neg (a ++ b) (a.size + i) (by rw [ByteArray.size_append]; omega)]

theorem getElem!_extract (a : ByteArray) {start stop i : Nat} (h : start + i < stop) (hs : stop ≤ a.size) :
    (a.extract start stop)[i]! = a[start + i]! := by
  have : i < (a.extract start stop).size := by rw [ByteArray.size_extract]; omega
  rw [getElem!_pos (a.extract start stop) i this, getElem!_pos a _ (by omega), ByteArray.getElem_extract]

end Compression
