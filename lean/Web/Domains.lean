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
  /-- “If an error was recorded in steps 1-4, then the operation has failed and a failure value is returned.” -/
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

/-- “Break the string into labels at U+002E ( . ) FULL STOP.” (UTS #46 §4, step 3) -/
def labels : List Nat → List (List Nat)
  | [] => [[]]
  | c :: cs => match Nat.beq c 0x2E, labels cs with
    | true, ls => [] :: ls
    | false, l :: ls => (c :: l) :: ls
    | false, [] => [[c]]

/-- “Otherwise join the labels using U+002E FULL STOP as a separator, and return the result.” (UTS #46 §4.2, step 5) -/
def join : List (List Nat) → List Nat
  | [] => []
  | [l] => l
  | l :: ls => l ++ 0x2E :: join ls

/-- “If the label starts with ‘xn--’”, which Punycode has to decode (UTS #46 §4, step 4). -/
def isPunycode : List Nat → Bool
  | x :: n :: h :: i :: _ => Nat.beq x 0x78 && Nat.beq n 0x6E && Nat.beq h 0x2D && Nat.beq i 0x2D
  | _ => false

/-- “If CheckHyphens, the label must not contain a U+002D HYPHEN-MINUS character in both the third and fourth positions.” -/
def hasHyphensInTheMiddle : List Nat → Bool
  | _ :: _ :: c :: d :: _ => Nat.beq c 0x2D && Nat.beq d 0x2D
  | _ => false

/-- “If CheckHyphens, the label must neither begin nor end with a U+002D HYPHEN-MINUS character.” -/
def hasHyphenAtAnEnd (l : List Nat) : Bool :=
  (l.head?.any (Nat.beq 0x2D)) || (l.getLast?.any (Nat.beq 0x2D))

/-- “… if UseSTD3ASCIIRules=true and the code point is an ASCII code point (U+0000..U+007F), then it must be a lowercase letter
(a-z), a digit (0-9), or a hyphen-minus (U+002D).” -/
def isStd3 (c : Nat) : Bool :=
  (Nat.ble 0x61 c && Nat.ble c 0x7A) || (Nat.ble 0x30 c && Nat.ble c 0x39) || Nat.beq c 0x2D

/-- The validity criteria (UTS #46 §4.1), as far as an ASCII label can fail them: “Each of the following criteria must be satisfied
for a non-empty label”. After the mapping every ASCII code point is *valid*, is in Normalization Form C, and is no combining mark. -/
def isValid (checkHyphens useStd3 : Bool) : List Nat → Bool
  | [] => true
  | l => !(checkHyphens && (hasHyphensInTheMiddle l || hasHyphenAtAnEnd l)) && (!useStd3 || l.all isStd3)

/-- “If the VerifyDnsLength flag is true, then verify DNS length restrictions.” (UTS #46 §4.2, step 4) “The length of the domain
name, excluding the root label and its dot, is from 1 to 253. The length of each label is from 1 to 63. … When VerifyDnsLength is
true, the empty root label is disallowed.” -/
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
