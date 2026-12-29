/-!
# ToASCII for domains in ASCII

The URL Standard runs Unicode's ToASCII (UTS #46 §4.2) on every domain (URL §3.3, domain parser ToASCII). For a domain of ASCII
code points without a label that starts with “xn--”, it needs neither Unicode's tables nor Punycode: these are its steps for such a
domain. For every other one there is no answer here, and a run stops, until the sub-project `unicode` has the whole operation
(spec 061 FR11).

The flags CheckBidi, CheckJoiners, Transitional_Processing and IgnoreInvalidPunycode change nothing for such a domain. They are about
right-to-left characters, U+200C and U+200D, characters beyond ASCII, and labels that start with “xn--”.

A domain is the list of its code points.
-/

namespace Web.Domains

/-- What comes of a domain. -/
inductive Result where
  | domain (codePoints : List Nat)
  /-- it has an error (UTS #46 §4.2, step 5) -/
  | failure
  /-- it needs Unicode's tables or Punycode -/
  | unsupported
deriving DecidableEq

def isAscii (c : Nat) : Bool := Nat.ble c 0x7F

/-- “Map” (UTS #46 §4, step 1). In IdnaMappingTable.txt the letters A to Z are *mapped*, each to its small letter, and every other
ASCII code point is *valid*. -/
def map (c : Nat) : Nat := match Nat.ble 0x41 c && Nat.ble c 0x5A with
  | true => c + 0x20
  | false => c

/-- The labels of a domain: what stands between its full stops (UTS #46 §4, step 3). -/
def labels : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs => match Nat.beq c 0x2E, labels cs with
    | true, ls => [] :: ls
    | false, l :: ls => (c :: l) :: ls
    | false, [] => [[c]]

/-- The domain that has these labels, with a full stop between each two (UTS #46 §4.2, step 6). -/
def join : List (List Nat) → List Nat
  | [] => []
  | [l] => l
  | l :: ls => l ++ 0x2E :: join ls

/-- Whether Punycode has to decode a label: those with “xn--” in front (UTS #46 §4, step 4). -/
def isPunycode : List Nat → Bool
  | x :: n :: h :: i :: _ => Nat.beq x 0x78 && Nat.beq n 0x6E && Nat.beq h 0x2D && Nat.beq i 0x2D
  | _ => false

/-- Whether two hyphens stand where criterion 2 of UTS #46 §4.1 allows none: behind the first two code points. CheckHyphens asks this. -/
def hasHyphensInTheMiddle : List Nat → Bool
  | _ :: _ :: c :: d :: _ => Nat.beq c 0x2D && Nat.beq d 0x2D
  | _ => false

/-- Whether a label has a hyphen as its first or its last code point. CheckHyphens asks this too (UTS #46 §4.1, criterion 3). -/
def hasHyphenAtAnEnd (l : List Nat) : Bool :=
  (l.head?.any (Nat.beq 0x2D)) || (l.getLast?.any (Nat.beq 0x2D))

/-- What UseSTD3ASCIIRules leaves of ASCII: the small letters, the digits and the hyphen (UTS #46 §4.1, criterion 7.3). -/
def isStd3 (c : Nat) : Bool :=
  (Nat.ble 0x61 c && Nat.ble c 0x7A) || (Nat.ble 0x30 c && Nat.ble c 0x39) || Nat.beq c 0x2D

/-- The validity criteria (UTS #46 §4.1), as far as an ASCII label can fail them. They are for labels that are not empty. After the mapping
every ASCII code point is *valid*, is in Normalization Form C, and is no combining mark. -/
def isValid (checkHyphens useStd3 : Bool) : List Nat → Bool
  | [] => true
  | l => !(checkHyphens && (hasHyphensInTheMiddle l || hasHyphenAtAnEnd l)) && (!useStd3 || l.all isStd3)

/-- What VerifyDnsLength asks for (UTS #46 §4.2, step 4): at most 253 code points in all, and 1 to 63 in each label. No label is empty
then, and neither is that of the root, which stands behind a full stop at the end. -/
def hasDnsLength (ls : List (List Nat)) : Bool :=
  Nat.ble (join ls).length 253 && ls.all fun l => Nat.ble 1 l.length && Nat.ble l.length 63

/-- ToASCII (UTS #46 §4.2) with these flags. -/
def toASCII (checkHyphens useStd3 verifyDnsLength : Bool) (domain : List Nat) : Result :=
  match domain.all isAscii with
  | false => .unsupported
  | true =>
    let ls := labels (domain.map map)
    match ls.any isPunycode, ls.all (isValid checkHyphens useStd3) && (!verifyDnsLength || hasDnsLength ls) with
    | true, _ => .unsupported
    | false, true => .domain (join ls)
    | false, false => .failure

theorem labels_ne_nil : ∀ d : List Nat, labels d ≠ []
  | [] => by simp [labels]
  | c :: cs => by unfold labels; split <;> simp

theorem join_cons_label (c : Nat) (l : List Nat) (ls : List (List Nat)) : join ((c :: l) :: ls) = c :: join (l :: ls) := by
  cases ls <;> rfl

/-- Breaking into labels and joining them changes nothing. -/
theorem join_labels : ∀ d : List Nat, join (labels d) = d
  | [] => rfl
  | c :: cs => by
    have ih := join_labels cs
    have hn := labels_ne_nil cs
    unfold labels
    split
    · next hc =>
      cases Nat.eq_of_beq_eq_true hc
      cases hl : labels cs with
      | nil => exact absurd hl hn
      | cons l ls => rw [hl] at ih; simp only [join, List.nil_append, ih]
    · next l ls _ hl => rw [hl] at ih; rw [join_cons_label, ih]
    · next hl => exact absurd hl hn

/-- Without the three flags, an ASCII domain only gets small letters: “the algorithm returns domain lowercased regardless” (URL §3.3,
domain parser, step 5). -/
theorem toASCII_relaxed {d : List Nat} (ha : d.all isAscii = true) (hp : (labels (d.map map)).any isPunycode = false) :
    toASCII false false false d = .domain (d.map map) := by
  have hv : (labels (d.map map)).all (isValid false false) = true := by
    simp only [List.all_eq_true]
    intro l _
    cases l <;> rfl
  simp only [toASCII, ha, hp, hv, Bool.not_false, Bool.true_or, Bool.and_true, join_labels]

end Web.Domains
