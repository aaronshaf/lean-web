import Ecma.Notation.NameMap

/-! # What holds of every entry of a table -/

namespace EcmaParse
open Ecma Ecma.Notation

/-- Whether `p` holds of every name in the map with its value. -/
def every {α : Type} (p : Name → α → Bool) : NameMap α → Bool
  | .leaf => true
  | .node k v l r => p k v && every p l && every p r

theorem every_find? {α : Type} {p : Name → α → Bool} : ∀ {m : NameMap α}, every p m = true →
    ∀ {x : Name} {v : α}, m.find? x = some v → p x v = true
  | .leaf, _, x, v, h => by cases h
  | .node k w l r, hp, x, v, h => by
    simp only [every, Bool.and_eq_true] at hp
    simp only [NameMap.find?] at h
    split at h
    · rename_i hk
      cases h
      rw [Nat.eq_of_beq_eq_true hk]; exact hp.1.1
    · split at h
      · exact every_find? hp.1.2 h
      · exact every_find? hp.2 h

end EcmaParse
