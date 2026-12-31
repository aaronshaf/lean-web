import Crypto.Asn1.Constraints
import Crypto.Ber.Strings

/-!
# Tables of X.680 beside what runs

The tags of types stand in the code where a type is read, the characters of two types of strings where a string is, and an item is read by the characters that begin it. X.680 has tables of these,
1, 2, 9 and 10, which `asn1-gen` reads from the text when the project is built. Here is proved that they say the same.
-/

namespace Crypto.Asn1

/-! ## Table 1: tags -/

/-- Whether a type has just the tag that Table 1 has in the row that begins so, or the one so many behind the first one of a row with several (X.680, 8.6). -/
def Form.isOfRow (own : Form) (row : String) (behind : Nat := 0) : Bool :=
  Gen.universalTags.any fun (first, last, words) => row.toList.isPrefixOf words.toList && own.tags == [universal (first + behind)] && last.all (first + behind ≤ ·)

/-- spec 063 FR8: each type that a word of the notation names has the tag that Table 1 gives it. -/
theorem tags_of_table :
    ([(.boolean, "Boolean", 0), (.integer [], "Integer", 0), (.bitString [], "Bitstring", 0), (.octetString, "Octetstring", 0), (.null, "Null", 0),
      (.objectIdentifier, "Object identifier", 0), (.useful "ObjectDescriptor", "Object descriptor", 0), (.external, "External", 0),
      (.real, "Real", 0), (.enumerated [("a", none)] none, "Enumerated", 0), (.embeddedPdv, "Embedded-pdv", 0), (.string "UTF8String", "UTF8String", 0),
      (.relativeOid, "Relative object", 0), (.time, "The time", 0), (.sequence default, "Sequence", 0),
      (.sequenceOf none .null, "Sequence", 0), (.set default, "Set", 0), (.setOf none .null, "Set", 0),
      (.useful "UTCTime", "UTCTime", 0), (.useful "GeneralizedTime", "UTCTime", 1),
      (.date, "DATE", 0), (.timeOfDay, "DATE", 1),
      (.dateTime, "DATE", 2), (.duration, "DATE", 3),
      (.iri, "OID", 0), (.relativeIri, "Relative OID", 0)] : List (Ty × String × Nat)).all
        (fun (type, row, behind) => (form { modules := [] } 2 default type).toOption.any (·.isOfRow row behind)) = true := by
  decide +kernel

/-- spec 063 FR8: so has every type of strings of Table 8, and CHARACTER STRING. -/
theorem tags_of_strings :
    ((Gen.stringTypes.map fun one => Ty.string one.1) ++ [Ty.characterString]).all (fun type => (form { modules := [] } 2 default type).toOption.any fun own =>
      own.isOfRow "UTF8String" || (List.range 6).any fun behind => own.isOfRow "Character" behind) = true := by
  decide +kernel

/-- Whether a type has just the tag that its definition is written with, for the three that X.680 defines by another type (X.680, 46.3, 47.3 and 48.3). -/
def Form.isDefinedWithTag (own : Form) (name : String) : Bool :=
  [Gen.generalizedTime, Gen.utcTime, Gen.objectDescriptor].any fun text => match scan text with
    | .ok (token :: _ :: _ :: _ :: number :: _, _) => token.item == .name name && own.tags.any fun tag => own.tags == [tag] && tag.class == .universal &&
        number.item == .number (toString tag.number)
    | _ => false

/-- spec 063 FR8: GeneralizedTime, UTCTime and ObjectDescriptor have the tags of their definitions. -/
theorem tags_of_definitions :
    ["GeneralizedTime", "UTCTime", "ObjectDescriptor"].all (fun name => (form { modules := [] } 2 default (.useful name)).toOption.any (·.isDefinedWithTag name)) = true := by
  decide +kernel

/-! ## Tables 9 and 10: characters of strings -/

/-- Whether a type of strings has a character by its table: a row has one by itself, all from its first to its last one, or the space, which stands there as a word (X.680, 41.2 and 41.4). -/
def isInTable (name : String) (code : Nat) : Bool :=
  (if name == "NumericString" then Gen.numericCharacters else if name == "PrintableString" then Gen.printableCharacters else []).any fun row => match row.2.toList with
    | [own] => code == own.toNat
    | first :: ',' :: more => first.toNat ≤ code && more.getLast?.any (code ≤ ·.toNat)
    | _ => code == 32

/-- spec 063 FR8: NumericString and PrintableString have the characters of their tables. -/
theorem characters_of_strings (name : String) (h : name = "NumericString" ∨ name = "PrintableString") (code : Nat) : hasCharacter name code = isInTable name code := by
  by_cases small : code < 128
  · have all : ∀ n : Fin 128, hasCharacter "NumericString" n = isInTable "NumericString" n ∧ hasCharacter "PrintableString" n = isInTable "PrintableString" n := by decide +kernel
    rcases h with rfl | rfl
    · exact (all ⟨code, small⟩).1
    · exact (all ⟨code, small⟩).2
  · have rows : ∀ name, (name = "NumericString" ∨ name = "PrintableString") → isInTable name code = false := by
      intro name h
      rcases h with rfl | rfl <;> simp [isInTable, Gen.numericCharacters, Gen.printableCharacters] <;> omega
    rw [rows name h]
    rcases h with rfl | rfl <;> simp [hasCharacter] <;> omega

/-! ## Table 2: the characters of the notation -/

/-- What an item can have (X.680, 11.1): the characters of Table 2, and the plus sign of an exponent, which the table lacks (docs/spec-issues/asn1-slips.md). -/
def isOfItem (c : Char) : Bool := isCharacter c || c == '+'

theorem isOfItem_of_small {p : Char → Bool} (small : ∀ c, p c = true → c.toNat < 128) (all : ∀ n : Fin 128, p (Char.ofNat n) = true → isOfItem (Char.ofNat n) = true) {c : Char}
    (h : p c = true) : isOfItem c = true := by
  have own := all ⟨c.toNat, small c h⟩
  simp only [Char.ofNat_toNat] at own
  exact own h

theorem isOfItem_of_isAlphanum {c : Char} (h : c.isAlphanum = true) : isOfItem c = true := by
  refine isOfItem_of_small (p := Char.isAlphanum) (fun c h => ?_) (by decide +kernel) h
  simp only [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, UInt32.le_iff_toNat_le, ge_iff_le] at h
  simp at h
  omega

theorem isOfItem_of_isDigit {c : Char} (h : c.isDigit = true) : isOfItem c = true :=
  isOfItem_of_isAlphanum (by simp [Char.isAlphanum, h])

theorem isOfItem_of_isHyphen {c : Char} (h : isHyphen c = true) : isOfItem c = true := by
  simp only [isHyphen, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with rfl | h
  · decide +kernel
  · simp [isOfItem, isCharacter, Gen.characters, h]

theorem all_nameLength (text : List Char) : (text.take (nameLength text)).all isOfItem = true := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    simp only [nameLength]
    split
    · rename_i h
      simp only [List.take_succ_cons, List.all_cons, isOfItem_of_isAlphanum h, ih, Bool.and_self]
    · split
      · rename_i h
        simp only [Bool.and_eq_true] at h
        simp only [List.take_succ_cons, List.all_cons, isOfItem_of_isHyphen h.1, ih, Bool.and_self]
      · simp

theorem all_digits (text : List Char) : (text.take (digits text)).all isOfItem = true := by
  induction text with
  | nil => rfl
  | cons c rest ih =>
    simp only [digits, List.takeWhile_cons] at ih ⊢
    split
    · rename_i h
      simp only [List.length_cons, List.take_succ_cons, List.all_cons, isOfItem_of_isDigit h, ih, Bool.and_self]
    · simp

/-- What stands in two pieces of a text one behind the other. -/
theorem all_take_add {p : Char → Bool} {text : List Char} {a b : Nat} (first : (text.take a).all p = true) (second : ((text.drop a).take b).all p = true) :
    (text.take (a + b)).all p = true := by
  rw [List.take_add, List.all_append, first, second, Bool.and_self]

theorem all_numberLength (text : List Char) : (text.take (numberLength text).1).all isOfItem = true := by
  have exponent : ∀ rest : List Char, (rest.take (match rest with
      | e :: more =>
        let sign := if more.head? == some '-' || more.head? == some '+' then 1 else 0
        let count := digits (more.drop sign)
        if (e == 'e' || e == 'E') && count != 0 then 1 + sign + count else 0
      | [] => 0)).all isOfItem = true := by
    intro rest
    cases rest with
    | nil => rfl
    | cons e more =>
      have isE : (e == 'e' || e == 'E') = true → isOfItem e = true := by
        intro h
        simp only [Bool.or_eq_true, beq_iff_eq] at h
        rcases h with rfl | rfl <;> decide +kernel
      by_cases hs : (more.head? == some '-' || more.head? == some '+') = true
      · simp only [hs, ite_true]
        split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          cases more with
          | nil => simp at hs
          | cons s left =>
            simp only [List.head?_cons, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] at hs
            have isSign : isOfItem s = true := by rcases hs with rfl | rfl <;> decide +kernel
            rw [show 1 + 1 + digits (List.drop 1 (s :: left)) = digits left + 1 + 1 by simp only [List.drop_succ_cons, List.drop_zero]; omega]
            simp only [List.take_succ_cons, List.all_cons, isE h.1, isSign, all_digits, Bool.and_self]
        · rfl
      · simp only [ite_eq_right hs, List.drop_zero]
        split
        · rename_i h
          simp only [Bool.and_eq_true] at h
          rw [show 1 + 0 + digits more = digits more + 1 by omega]
          simp only [List.take_succ_cons, List.all_cons, isE h.1, all_digits, Bool.and_self]
        · rfl
  simp only [numberLength]
  refine all_take_add ?_ (exponent _)
  split
  · exact all_digits text
  · rename_i more _ here
    refine all_take_add (all_take_add (all_digits text) ?_) ?_
    · rw [here]
      show (['.'] : List Char).all isOfItem = true
      decide +kernel
    · rw [← List.drop_drop, here]; exact all_digits more
  · exact all_digits text

/-- What begins with a sign has the sign's characters there. -/
theorem all_sign {sign : String} {text : List Char} (isIn : sign ∈ signs) (h : sign.toList.isPrefixOf text = true) : (text.take sign.length).all isOfItem = true := by
  have all : signs.all (·.toList.all isOfItem) = true := by decide +kernel
  obtain ⟨rest, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
  have length : sign.length = sign.toList.length := String.length_toList.symm
  rw [length, List.take_left]
  exact List.all_eq_true.mp all sign isIn

/-- Whether an item can have characters of its own in it: a string or a value in XML (X.680, 11.2 to 11.4). -/
def Item.hasOthers : Item → Bool
  | .bits _ | .hex _ | .quoted _ | .xml _ => true
  | _ => false

/-- spec 063 FR8: every other item has these characters only. -/
theorem characters_of_item {isValue afterAt : Bool} {text : List Char} {own : Item} {n : Nat} (h : item isValue text afterAt = .ok (own, n))
    (isPlain : own.hasOthers = false) : (text.take n).all isOfItem = true := by
  cases text with
  | nil => simp [item] at h
  | cons c rest =>
    simp only [item] at h
    split at h
    · cases h; exact all_nameLength _
    split at h
    · cases h; exact all_numberLength _
    split at h
    · rename_i isField
      have isFirst : isOfItem c = true := by
        rw [beq_iff_eq.mp isField]
        decide +kernel
      generalize hn : (if rest.head?.any Char.isAlpha = true then nameLength rest else 0) = length at h
      have here : (rest.take length).all isOfItem = true := by
        rw [← hn]
        split
        · exact all_nameLength rest
        · rfl
      split at h
      · cases h
      · cases h
        simp only [List.take_succ_cons, List.all_cons, isFirst, here, Bool.and_self]
    split at h
    · split at h <;> first | (cases h; simp [Item.hasOthers] at isPlain) | cases h
    split at h
    · split at h <;> first | (cases h; simp [Item.hasOthers] at isPlain) | cases h
    split at h
    · split at h <;> first | (cases h; simp [Item.hasOthers] at isPlain) | cases h
    split at h
    · rename_i isPoint
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at isPoint
      obtain ⟨_, rfl⟩ := isPoint
      simp only [List.take_succ_cons, List.take_zero]
      decide +kernel
    split at h
    · rename_i found
      cases h
      have begins := List.find?_some found
      exact all_sign (List.mem_of_find?_eq_some found) begins
    · cases h

end Crypto.Asn1
