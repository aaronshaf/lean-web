import Pdf.Gen.Data.Syntax

/-!
# The characters of a file (ISO 32000-2, 7.2)

Every byte of a file is a character, but for what is in a string, in a stream or in a comment, and there are three classes of them. Only the
number of a byte counts here, and not what it can mean elsewhere.

Said for whoever sends a file, and nothing to a reader: 0x609a357c. What has to stand at the beginning of a line (0x272e18a0) is looked at
where that is read.
-/

namespace Pdf

/-- The classes of characters (7.2.3). -/
inductive Class where
  | regular
  | delimiter
  | whiteSpace
deriving DecidableEq, Repr, Inhabited

/-- The class of a character: tables 1 and 2 have the white space and the delimiters, and all others are regular. Two of the delimiters have
a note there, for they are only some in a function of type 4 (7.10.5). -/
def Class.of (isInFunction : Bool) (code : Nat) : Class :=
  if Gen.whiteSpaceCharacters.any (·.code == code) then .whiteSpace
  else if Gen.delimiterCharacters.any (fun one => one.code == code && (isInFunction || one.prose.isEmpty)) then .delimiter
  else .regular

/-- The same for all bytes, to be looked up. -/
def Class.all (isInFunction : Bool) : Array Class := Array.ofFn (n := 256) fun code => .of isInFunction code

def Class.inFile : Array Class := Class.all false
def Class.inFunction : Array Class := Class.all true

def isWhite (c : UInt8) : Bool := Class.inFile[c.toNat]! == .whiteSpace

def isRegular (c : UInt8) : Bool := Class.inFile[c.toNat]! == .regular

/-- The two characters that end a line (0x5cdfafcc). -/
def isLineEnd (c : UInt8) : Bool := c == 0x0d || c == 0x0a

/-- Behind the end of a line that is at a place: CARRIAGE RETURN and LINE FEED together are one (0xc9897711). -/
def behindLineEnd (bytes : ByteArray) (pos : Nat) : Nat :=
  if bytes[pos]? = some 0x0d && bytes[pos + 1]? = some 0x0a then pos + 2 else pos + 1

/-- The end of the line that a place is in: that of the data where nothing ends it. -/
def lineEnd (bytes : ByteArray) : (fuel pos : Nat) → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    match bytes[pos]? with
    | none => pos
    | some c => if isLineEnd c then pos else lineEnd bytes fuel (pos + 1)

/-- The next place without white space. -/
def skipWhite (bytes : ByteArray) : (fuel pos : Nat) → Nat
  | 0, pos => pos
  | fuel + 1, pos => if bytes[pos]?.any isWhite then skipWhite bytes fuel (pos + 1) else pos

/-- The next place that has neither white space nor a comment. A comment goes from `%` to the end of its line and counts as one character of
white space (7.2.4: 0x83127eca, 0x8c6cb109), and any number of them is as good as one (0xc3adcb16). -/
def skip (bytes : ByteArray) : (fuel pos : Nat) → Nat
  | 0, pos => pos
  | fuel + 1, pos =>
    match bytes[pos]? with
    | none => pos
    | some c =>
      if isWhite c then skip bytes fuel (pos + 1)
      else if c == '%'.toUInt8 then skip bytes fuel (lineEnd bytes bytes.size (pos + 1))
      else pos

/-- The regular characters from a place on, and the place behind them: together they are one token (0x32a25a0a). -/
def regular (bytes : ByteArray) (classes : Array Class := Class.inFile) : (fuel pos : Nat) → (before : List UInt8) → List UInt8 × Nat
  | 0, pos, before => (before.reverse, pos)
  | fuel + 1, pos, before =>
    match bytes[pos]? with
    | none => (before.reverse, pos)
    | some c =>
      if classes[c.toNat]! == .regular then regular bytes classes fuel (pos + 1) (c :: before) else (before.reverse, pos)

/-- A text whose characters are these bytes. -/
def text (bytes : List UInt8) : String := .ofList (bytes.map fun c => Char.ofNat c.toNat)

end Pdf
