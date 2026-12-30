import Unicode.Collation.Laws
import Unicode.Text

/-!
# The order of strings

The comparison of `Unicode.Collation.Keys` for a `String`, by the default table of the newest version of Unicode unless
another one is given.
-/

namespace Unicode

open Collation

/-- Which of two strings comes first by Unicode's collation algorithm, or whether they are equal. -/
def String.collate (s t : String) (settings : Settings := {}) (db : Database := reference) : Ordering :=
  ({ table := ofDatabase db, settings } : Collator).compare (codePoints s) (codePoints t)

namespace Collation

variable {db : Database}

/-- spec 061 FR5, FR20: a string is equal to its canonical forms, with all settings. -/
theorem collate_normalize (h : db ∈ editions) (s : String) (form : Form) (settings : Settings) (hf : form.isCompatible = false) :
    String.collate s (String.normalize s form db) settings db = .eq := by
  refine Collator.compare_of_areEquivalent (c := { table := ofDatabase db, settings }) h ?_
  rw [codePoints_normalize h]
  have := (Database.areEquivalent_iff h form (String.codePoints s) (db.normalize form (String.codePoints s))).2
    (Database.normalize_idempotent h form _).symm
  rwa [hf] at this

end Collation

end Unicode
