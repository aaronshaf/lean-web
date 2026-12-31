import Unicode.Idna.Punycode
import Unicode.Normalization.Forms

/-!
# Domain names in Unicode

UTS #46 §4: what a program makes of a domain name that somebody writes, as ASCII for the network (`toASCII`) and as text for a person (`toUnicode`). A domain is the list of its code points.
Whatever is wrong with one is recorded with its name in `IdnaTestV2.txt`, and the conversion goes on (§4, before the steps).

* The table of §5 and its derivation (§6) are the Character Database's: `Database.idnaStatus`, `idnaMapping` and `idna2008`.
* Punycode is RFC 3492 (`Punycode`), the Bidi rule RFC 5893 §2, and the joiners' contexts are RFC 5892, appendix A.1 and A.2.
-/

namespace Unicode.Idna

/-! ## Flags and errors -/

/-- The flags of §4 and §4.2. -/
structure Flags where
  checkHyphens : Bool := true
  checkBidi : Bool := true
  checkJoiners : Bool := true
  useStd3AsciiRules : Bool := true
  /-- Deprecated: `ß`, the final sigma and the joiners become what IDNA2003 made of them. -/
  transitionalProcessing : Bool := false
  verifyDnsLength : Bool := true
  ignoreInvalidPunycode : Bool := false
deriving Repr, DecidableEq

/-- What can be wrong with a domain, by the names of `IdnaTestV2.txt`: `p4` is §4 step 4, `v1` to `v7` are the criteria of §4.1, `u1` is what UseSTD3ASCIIRules asks for there, `a4_1` and
`a4_2` are §4.2 step 4, `b1` to `b6` the conditions of RFC 5893 §2, `c1` and `c2` the contexts of RFC 5892, and `x4_2` says that a label is empty where only ToASCII calls it an error. -/
inductive Error where
  | p4
  | v1 | v2 | v3 | v4 | v5 | v6 | v7
  | u1
  /-- Punycode can't encode a label (§4.2, step 3). RFC 3492 fails only where its integers are too small, and ours have no size: what is left are labels with a surrogate. -/
  | a3
  | a4_1 | a4_2
  | b1 | b2 | b3 | b4 | b5 | b6
  | c1 | c2
  | x4_2
deriving Repr, DecidableEq, Inhabited

/-- As the file writes it. -/
def Error.name : Error → String
  | .p4 => "P4"
  | .v1 => "V1" | .v2 => "V2" | .v3 => "V3" | .v4 => "V4" | .v5 => "V5" | .v6 => "V6" | .v7 => "V7"
  | .u1 => "U1"
  | .a3 => "A3" | .a4_1 => "A4_1" | .a4_2 => "A4_2"
  | .b1 => "B1" | .b2 => "B2" | .b3 => "B3" | .b4 => "B4" | .b5 => "B5" | .b6 => "B6"
  | .c1 => "C1" | .c2 => "C2"
  | .x4_2 => "X4_2"

/-! ## Labels -/

/-- The labels of a domain: what stands between its full stops (§4, step 3). An empty domain has one, which is empty. -/
def labels : (domain : List Nat) → List (List Nat)
  | [] => [[]]
  | c :: cs => if c = 0x2E then [] :: labels cs else match labels cs with
    | l :: ls => (c :: l) :: ls
    | [] => [[c]]

/-- Labels with a full stop between each two (§4.2, step 6). -/
def join : List (List Nat) → List Nat
  | [] => []
  | [l] => l
  | l :: ls => l ++ 0x2E :: join ls

def isAscii (c : Nat) : Bool := Nat.blt c 0x80

/-- “xn--” in front of a label says that Punycode follows. -/
def prefix_ : List Nat := [0x78, 0x6E, 0x2D, 0x2D]

/-- What follows “xn--”, in a label that starts with it. -/
def behindPrefix? : List Nat → Option (List Nat)
  | 0x78 :: 0x6E :: 0x2D :: 0x2D :: rest => some rest
  | _ => none

/-- Whether the third and the fourth code point are both hyphens (§4.1, criterion 2). -/
def hasHyphensInTheMiddle : List Nat → Bool
  | _ :: _ :: 0x2D :: 0x2D :: _ => true
  | _ => false

/-- A label that starts with “xn--” has two hyphens in the middle, so criterion 2 says of it what criterion 4 would (§4.1). -/
theorem hyphens_of_prefix {label rest : List Nat} (h : behindPrefix? label = some rest) : hasHyphensInTheMiddle label = true := by
  unfold behindPrefix? at h
  split at h
  · rfl
  · cases h

variable (db : Database)

/-! ## Mapping (§4, step 1) -/

/-- What a code point becomes. -/
def mapOne (isTransitional : Bool) (c : Nat) : List Nat :=
  let mapped := (db.idnaMapping c).getD []
  match db.idnaStatus c with
  | .disallowed | .valid => [c]
  | .ignored => []
  | .mapped => if isTransitional && Nat.beq c 0x1E9E then [0x73, 0x73] else mapped
  | .deviation => if isTransitional then mapped else [c]

/-! ## The joiners (RFC 5892, appendix A.1 and A.2) -/

/-- The value `Virama` of Canonical_Combining_Class. -/
def virama : Nat := 9

/-- Whether the character right before a place is a virama. `before` has what stands before it, the last one first. -/
def isBehindVirama (before : List Nat) : Bool := match before with
  | c :: _ => Nat.beq (db.canonicalCombiningClass c) virama
  | [] => false

/-- The first character that is not transparent to joining. -/
def nextJoining : List Nat → JoiningType
  | [] => .Non_Joining
  | c :: cs => match db.joiningType c with
    | .Transparent => nextJoining cs
    | other => other

/-- A.1: U+200C stands behind a virama, or between two characters that join across it: one that joins on its left side before it, and one that joins on its right side behind it. -/
def isNonJoinerAllowed (before behind : List Nat) : Bool :=
  isBehindVirama db before ||
    ([.Left_Joining, .Dual_Joining].contains (nextJoining db before) && [.Right_Joining, .Dual_Joining].contains (nextJoining db behind))

/-- What is wrong with the joiners of a label (§4.1, criterion 8): `c1` for a U+200C and `c2` for a U+200D that stands where it may not. `before` is the part that was looked at, reversed. -/
def joinerErrors (before : List Nat) : List Nat → List Error
  | [] => []
  | c :: cs =>
    let rest := joinerErrors (c :: before) cs
    if c = 0x200C && !isNonJoinerAllowed db before cs then .c1 :: rest
    else if c = 0x200D && !isBehindVirama db before then .c2 :: rest
    else rest

/-! ## The Bidi rule (RFC 5893 §2) -/

/-- Whether a domain is a Bidi domain name: it has a character of the class R, AL or AN (RFC 5893 §1.4). -/
def isBidiDomain (domain : List Nat) : Bool := domain.any fun c => [.R, .AL, .AN].contains (db.bidiClass c)

/-- The class of the last character of a label that is no nonspacing mark. -/
def lastClass? (classes : List BidiClass) : Option BidiClass := (classes.reverse.dropWhile (· == .NSM)).head?

/-- What a label that is not empty has wrong by the six conditions of the rule. The first character says what kind of label it is; where it says neither, that is what is wrong, and no other condition
is about such a label. -/
def bidiErrors (label : List Nat) : List Error :=
  let classes := label.map db.bidiClass
  let only (allowed : List BidiClass) (e : Error) := if classes.all allowed.contains then [] else [e]
  let ends (allowed : List BidiClass) (e : Error) := if (lastClass? classes).any allowed.contains then [] else [e]
  match classes.head? with
  | some .R | some .AL =>
    only [.R, .AL, .AN, .EN, .ES, .CS, .ET, .ON, .BN, .NSM] .b2 ++ ends [.R, .AL, .EN, .AN] .b3 ++ if classes.contains .EN && classes.contains .AN then [.b4] else []
  | some .L => only [.L, .EN, .ES, .CS, .ET, .ON, .BN, .NSM] .b5 ++ ends [.L, .EN] .b6
  | _ => [.b1]

/-! ## The validity criteria (§4.1) -/

/-- What UseSTD3ASCIIRules leaves of ASCII: `a` to `z`, `0` to `9` and the hyphen. -/
def isStd3 (c : Nat) : Bool := (Nat.ble 0x61 c && Nat.ble c 0x7A) || (Nat.ble 0x30 c && Nat.ble c 0x39) || Nat.beq c 0x2D

/-- Whether a character is a combining mark: its General_Category is one of Mark's. -/
def isMark (c : Nat) : Bool := match db.generalCategory c with
  | .Mn | .Mc | .Me => true
  | _ => false

/-- Whether a code point has a status that a label may have (criterion 7). -/
def isStatusAllowed (isTransitional : Bool) (c : Nat) : Bool := match db.idnaStatus c with
  | .valid => true
  | .deviation => !isTransitional
  | _ => false

/-- What a label has wrong by the criteria; an empty one has nothing. `isBidi` says whether the domain is a Bidi domain name. Criterion 4 is only for a caller without CheckHyphens; with it,
criterion 2 refuses every such label already (`hyphens_of_prefix`), and `v4` is noted beside `v2`, as `IdnaTestV2.txt` does. -/
def criteria (flags : Flags) (isTransitional isBidi : Bool) (label : List Nat) : List Error :=
  let whenever (is : Bool) (e : Error) : List Error := if is then [e] else []
  if label.isEmpty then [] else
    whenever (db.normalize .nfc label != label) .v1 ++
    whenever (flags.checkHyphens && hasHyphensInTheMiddle label) .v2 ++
    whenever (flags.checkHyphens && (label.head? == some 0x2D || label.getLast? == some 0x2D)) .v3 ++
    whenever (behindPrefix? label).isSome .v4 ++
    whenever (label.contains 0x2E) .v5 ++
    whenever ((label.head?.map (isMark db)).getD false) .v6 ++
    whenever (!label.all (isStatusAllowed db isTransitional)) .v7 ++
    whenever (flags.useStd3AsciiRules && label.any fun c => isAscii c && !isStd3 c) .u1 ++
    (if flags.checkJoiners then joinerErrors db [] label else []) ++
    (if flags.checkBidi && isBidi then bidiErrors db label else [])

/-! ## The processing (§4) -/

/-- A label after step 4.1, what was wrong with it, and whether the criteria are still to be looked at, and with which processing. -/
structure Converted where
  label : List Nat
  errors : List Error := []
  /-- Whether transitional processing holds for the criteria; `none` where the steps go on with the next label. -/
  next : Option Bool

/-- Step 4: the label that Punycode stands for, if it does. -/
def convert (flags : Flags) (label : List Nat) : Converted := match behindPrefix? label with
  | none => { label, next := some flags.transitionalProcessing }
  | some rest =>
    if !label.all isAscii then { label, errors := [.p4], next := none }
    else match Punycode.decode rest with
      | none => { label, errors := if flags.ignoreInvalidPunycode then [] else [.p4], next := none }
      | some text => { label := text, errors := if text.isEmpty || text.all isAscii then [.p4] else [], next := some false }

/-- The steps of §4: the labels that a domain becomes, and what is wrong with it. -/
def process (flags : Flags) (domain : List Nat) : List (List Nat) × List Error :=
  let mapped := domain.flatMap (mapOne db flags.transitionalProcessing)
  let converted := (labels (db.normalize .nfc mapped)).map (convert flags)
  let texts := converted.map (·.label)
  let isBidi := isBidiDomain db texts.flatten
  let errors := converted.flatMap fun c => c.errors ++ match c.next with
    | some isTransitional => criteria db flags isTransitional isBidi c.label
    | none => []
  (texts, errors)

/-! ## ToASCII and ToUnicode (§4.2, §4.3) -/

/-- A surrogate is no character, so no code point of a text. -/
def isSurrogate (c : Nat) : Bool := Nat.ble 0xD800 c && Nat.ble c 0xDFFF

/-- A label for the network, and what is wrong with it (§4.2, step 3). One that can't be encoded stays as it is. -/
def labelToAscii (label : List Nat) : List Nat × List Error :=
  if label.all isAscii then (label, []) else if label.any isSurrogate then (label, [.a3]) else (prefix_ ++ Punycode.encode label, [])

/-- What VerifyDnsLength asks for (§4.2, step 4): 1 to 253 code points without the root label and its dot, and 1 to 63 in each label. The root label is one that is empty, and it is an
error here, as the note of the step says. -/
def lengthErrors (ls : List (List Nat)) : List Error :=
  let withoutRoot := match ls.getLast? with
    | some [] => ls.dropLast
    | _ => ls
  let length := (join withoutRoot).length
  (if 1 ≤ length && length ≤ 253 then [] else [.a4_1]) ++ (if ls.all fun l => 1 ≤ l.length && l.length ≤ 63 then [] else [.a4_2])

/-- What a domain becomes, with everything that is wrong with it. A caller that gets errors has no result (§4.2, step 5); the text is what `IdnaTestV2.txt` compares. -/
structure Result where
  domain : List Nat
  errors : List Error
deriving Repr, DecidableEq

/-- ToASCII (§4.2), with what the domain becomes even when something is wrong. -/
def toAsciiWithErrors (flags : Flags) (domain : List Nat) : Result :=
  let (texts, errors) := process db flags domain
  let converted := texts.map labelToAscii
  let ls := converted.map (·.1)
  { domain := join ls, errors := errors ++ converted.flatMap (·.2) ++ if flags.verifyDnsLength then lengthErrors ls else [] }

/-- ToUnicode (§4.3): it always gives a text, and says what is wrong. -/
def toUnicode (flags : Flags) (domain : List Nat) : Result :=
  let (texts, errors) := process db flags domain
  { domain := join texts, errors }

/-- ToASCII (§4.2): the domain in ASCII, or what is wrong with it. -/
def toAscii (flags : Flags) (domain : List Nat) : Except (List Error) (List Nat) := match toAsciiWithErrors db flags domain with
  | { domain, errors := [] } => .ok domain
  | { errors, .. } => .error errors

/-- What `IdnaTestV2.txt` says of ToUnicode beside the steps: `x4_2`, that a label is empty that is not the root's. ToASCII calls that an error with VerifyDnsLength. -/
def emptyLabelErrors (domain : List Nat) : List Error :=
  let ls := labels domain
  let own := if ls.length = 1 then ls else match ls.getLast? with
    | some [] => ls.dropLast
    | _ => ls
  if own.any (·.isEmpty) then [.x4_2] else []

end Unicode.Idna
