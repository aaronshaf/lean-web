import Unicode.Casing.Mappings
import Unicode.Idna.Processing

/-!
# The domain names of IDNA2008

RFC 5892 says of every code point whether a domain name may have it, by a derived property (§2, §3) and by rules for those that need a context (appendix A). RFC 5891 §5 says what a label has to be so
that somebody looks it up, and what it is looked up as.

Browsers do UTS #46 (`Unicode.Idna.toAscii`), which takes the rules for joiners from here. What of a label is valid there and not here is in the fourth column of its table (`Database.idna2008`), and
`unicode/idna` compares that with the property for every code point.
-/

namespace Unicode.Idna.Idna2008

variable (db : Database)

/-! ## The derived property (RFC 5892 §1 to §3) -/

/-- What a domain name may do with a code point (§1). -/
inductive Status where
  | pvalid
  /-- One of the joiners: a label may have it where its rule holds. -/
  | contextJ
  /-- Another character that needs a context. -/
  | contextO
  | disallowed
  | unassigned
deriving Repr, DecidableEq, Inhabited

/-- §2.1, LetterDigits. -/
def isLetterOrDigit (c : Nat) : Bool := [.Ll, .Lu, .Lo, .Nd, .Lm, .Mn, .Mc].contains (db.generalCategory c)

/-- §2.2, Unstable: what normalization and folding make another text of. -/
def isUnstable (c : Nat) : Bool := db.normalize .nfkc (db.toCasefold (db.normalize .nfkc [c])) != [c]

/-- §2.3, IgnorableProperties. -/
def isIgnorable (c : Nat) : Bool := db.isDefaultIgnorableCodePoint c || db.isWhiteSpace c || db.isNoncharacterCodePoint c

/-- §2.4, IgnorableBlocks. -/
def isInIgnorableBlock (c : Nat) : Bool := [.Combining_Diacritical_Marks_For_Symbols, .Musical_Symbols, .Ancient_Greek_Musical_Notation].contains (db.block c)

/-- §2.6, Exceptions, with their values: the middle dots, signs and digits need a context, six characters are valid that would not be, and ten are not that would be. -/
def exception? (c : Nat) : Option Status :=
  if [0xDF, 0x3C2, 0x6FD, 0x6FE, 0xF0B, 0x3007].contains c then some .pvalid
  else if [0xB7, 0x375, 0x5F3, 0x5F4, 0x30FB].contains c || (0x660 ≤ c && c ≤ 0x669) || (0x6F0 ≤ c && c ≤ 0x6F9) then some .contextO
  else if [0x640, 0x7FA, 0x302E, 0x302F, 0x3031, 0x3032, 0x3033, 0x3034, 0x3035, 0x303B].contains c then some .disallowed
  else none

/-- §2.7, BackwardCompatible: code points that keep a value which a later version of Unicode would change. There are none (RFC 6452 looked at the first that could have been one). -/
def backwardCompatible? (_ : Nat) : Option Status := none

/-- §2.9, OldHangulJamo. -/
def isOldHangulJamo (c : Nat) : Bool := [.Leading_Jamo, .Vowel_Jamo, .Trailing_Jamo].contains (db.hangulSyllableType c)

/-- §2.10, Unassigned. -/
def isUnassigned (c : Nat) : Bool := db.generalCategory c == .Cn && !db.isNoncharacterCodePoint c

/-- The property of a code point: the first category that it is in decides (§3). `isStd3` is §2.5, LDH. -/
def status (c : Nat) : Status :=
  match exception? c, backwardCompatible? c with
  | some s, _ | none, some s => s
  | none, none =>
    if isUnassigned db c then .unassigned
    else if isStd3 c then .pvalid
    else if db.isJoinControl c then .contextJ
    else if isUnstable db c || isIgnorable db c || isInIgnorableBlock db c || isOldHangulJamo db c then .disallowed
    else if isLetterOrDigit db c then .pvalid
    else .disallowed

/-! ## The contextual rules (RFC 5892, appendix A) -/

/-- Whether a character has the context that the registry asks for, or `none` where the registry has no rule for it. `before` has the characters before it in the label, the last one first, and
`behind` those behind it. Where a rule asks for a character that isn't there, its result is undefined, which is not “true” (appendix A). -/
def rule? (before behind : List Nat) (c : Nat) : Option Bool :=
  let label := before ++ behind
  let script (at_ : List Nat) (s : Script) := (at_.head?.map (db.script · == s)).getD false
  if c = 0x200C then some (isNonJoinerAllowed db before behind)
  else if c = 0x200D then some (isBehindVirama db before)
  -- A.3: the middle dot of Catalan stands between two `l`.
  else if c = 0xB7 then some (before.head? == some 0x6C && behind.head? == some 0x6C)
  -- A.4: the sign for numbers in front of a Greek character. A.5, A.6: geresh and gershayim behind a Hebrew one.
  else if c = 0x375 then some (script behind .Greek)
  else if c = 0x5F3 || c = 0x5F4 then some (script before .Hebrew)
  -- A.7: the middle dot of Katakana in a label that has a character of Japanese.
  else if c = 0x30FB then some (label.any fun d => [.Hiragana, .Katakana, .Han].contains (db.script d))
  -- A.8, A.9: the two rows of digits don't stand in one label.
  else if 0x660 ≤ c ∧ c ≤ 0x669 then some (!label.any fun d => 0x6F0 ≤ d && d ≤ 0x6F9)
  else if 0x6F0 ≤ c ∧ c ≤ 0x6F9 then some (!label.any fun d => 0x660 ≤ d && d ≤ 0x669)
  else none

/-! ## The lookup of a label (RFC 5891 §5) -/

/-- Why a label isn't looked up (§5.3, §5.4). -/
inductive Refusal where
  /-- It isn't in NFC. -/
  | normalization
  /-- It has two hyphens in the third and the fourth place. -/
  | hyphens
  /-- It begins with a combining mark. -/
  | combiningMark
  /-- It has a code point that is not allowed, that has no rule or not the context of its rule, or that isn't assigned. -/
  | character (c : Nat)
  /-- It is in a Bidi domain name and doesn't satisfy the rule of RFC 5893. -/
  | bidi
  /-- It begins with “xn--”, and what follows is no Punycode, or not that of the text it stands for. -/
  | punycode
deriving Repr, DecidableEq

/-- Whether one character of a label may be looked up. Only the rules of the joiners are asked at a lookup; of the others there only has to be one (§5.4, and “Lookup” in RFC 5892, appendix A). -/
def isCharacterAllowed (before behind : List Nat) (c : Nat) : Bool := match status db c with
  | .pvalid => true
  | .contextJ => rule? db before behind c == some true
  | .contextO => (rule? db before behind c).isSome
  | .disallowed | .unassigned => false

/-- The first character that isn't allowed. -/
def wrongCharacter? (before : List Nat) : List Nat → Option Nat
  | [] => none
  | c :: behind => if isCharacterAllowed db before behind c then wrongCharacter? (c :: before) behind else some c

/-- The rule of RFC 5893, which a program may leave out at a lookup (§5.4) and which is asked here: every label of a Bidi domain name has to satisfy it, and “even LTR labels and pure ASCII labels have
to be tested” (RFC 5893 §2). An empty one, as the root has, has no character that it could be about. -/
def isBidiSatisfied (isBidi : Bool) (label : List Nat) : Bool := !isBidi || label.isEmpty || (bidiErrors db label).isEmpty

/-- What §5.4 finds wrong with a text that isn't ASCII. -/
def refusal? (isBidi : Bool) (label : List Nat) : Option Refusal :=
  if db.normalize .nfc label != label then some .normalization
  else if hasHyphensInTheMiddle label then some .hyphens
  else if (label.head?.map (isMark db)).getD false then some .combiningMark
  else match wrongCharacter? db [] label with
    | some c => some (.character c)
    | none => if isBidiSatisfied db isBidi label then none else some .bidi

/-- A letter A to Z as a small one. -/
def lowercase (c : Nat) : Nat := if 0x41 ≤ c ∧ c ≤ 0x5A then c + 0x20 else c

/-- What a label is looked up as (§5.3 to §5.5): one in ASCII as it is, any other as its Punycode behind “xn--”. One that is in that form already is converted back and forth, and refused when it doesn't
come out the same. -/
def lookupLabel (isBidi : Bool) (label : List Nat) : Except Refusal (List Nat) :=
  let encoded (text : List Nat) : Except Refusal (List Nat) := match refusal? db isBidi text with
    | some why => .error why
    | none => .ok (labelToAscii text).1
  if !label.all isAscii then encoded label else
    let lower := label.map lowercase
    match behindPrefix? lower with
    | none => if isBidiSatisfied db isBidi label then .ok label else .error .bidi
    | some rest => match Punycode.decode rest with
      | none => .error .punycode
      | some text => do
        if text.all isAscii then .error .punycode else
          let again ← encoded text
          if again = lower then .ok lower else .error .punycode

/-- What a domain is looked up as (§5.6), or why not. Its text is in NFC first (§5.2); whether it is a Bidi domain name is a matter of all its labels (RFC 5893 §1.4). -/
def lookup (domain : List Nat) : Except Refusal (List Nat) := do
  let ls := labels (db.normalize .nfc domain)
  let text (label : List Nat) : List Nat := match behindPrefix? (label.map lowercase) with
    | some rest => (Punycode.decode rest).getD label
    | none => label
  let isBidi := isBidiDomain db (ls.flatMap text)
  return join (← ls.mapM (lookupLabel db isBidi))

end Unicode.Idna.Idna2008
