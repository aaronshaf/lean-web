import Net.Http.Base64

/-!
# Structured fields

The fields of HTTP that are defined as lists, dictionaries or items, all in the same way (RFC 9651): what their values are (RFC
9651, 3), how they are written (RFC 9651, 4.1) and how they are read (RFC 9651, 4.2). The functions are the algorithms of the
text, step by step. A failure is `none`: then the whole field counts as if it were not there.

The grammar of the same fields, which the text only has to show how they look (RFC 9651, C), is `Net.Grammar.StructuredFields`.
-/

namespace Net.Structured

/-! ## Values -/

/-- A value without parameters (RFC 9651, 3.3). -/
inductive Bare where
  /-- "Integers have a range of -999,999,999,999,999 to 999,999,999,999,999 inclusive" (RFC 9651, 3.3.1). -/
  | integer (value : Int)
  /-- "Decimals are numbers with an integer and a fractional component" (RFC 9651, 3.3.2). One with more digits is rounded when
  it is written. -/
  | decimal (value : Rat)
  /-- "Strings are zero or more printable ASCII [RFC0020] characters" (RFC 9651, 3.3.3). -/
  | string (value : String)
  /-- "Tokens are short textual words" (RFC 9651, 3.3.4). -/
  | token (value : String)
  /-- Bytes (RFC 9651, 3.3.5). -/
  | bytes (value : Bytes)
  /-- True or false (RFC 9651, 3.3.6). -/
  | boolean (value : Bool)
  /-- Seconds since 1970-01-01T00:00:00Z, "excluding leap seconds" (RFC 9651, 3.3.7). -/
  | date (seconds : Int)
  /-- A string of any characters of Unicode: a `String` of Lean has no surrogates either (RFC 9651, 3.3.8). -/
  | display (value : String)
deriving DecidableEq, Repr

/-- An ordered map from keys to values. Each key is there once. -/
abbrev Map (α : Type) := List (String × α)

namespace Map

variable {α : Type}

/-- The value of a key. -/
def get? (map : Map α) (key : String) : Option α :=
  map.lookup key

/-- The value at a place: "Implementations MUST provide access to Parameters both by index and by key" (RFC 9651, 3.1.2), and to
dictionaries (RFC 9651, 3.2). -/
def at? (map : Map α) (i : Nat) : Option (String × α) :=
  map[i]?

/-- With this value for a key: one that is there is overwritten where it stands, and another one comes to the end. -/
def set (map : Map α) (key : String) (value : α) : Map α :=
  if map.any (·.1 == key) then map.map fun own => if own.1 == key then (key, value) else own
  else map ++ [(key, value)]

end Map

/-- "Parameters are an ordered map of key-value pairs that are associated with an Item (Section 3.3) or Inner List" (RFC 9651,
3.1.2). Their values have no parameters themselves. -/
abbrev Parameters := Map Bare

/-- A value with its parameters (RFC 9651, 3.3). -/
structure Item where
  bare : Bare
  parameters : Parameters := []
deriving DecidableEq, Repr

/-- A member of a list or a dictionary: "Lists and Dictionaries are containers; their members can be Items or Inner Lists (which
are themselves arrays of Items)" (RFC 9651, 3). -/
inductive Member where
  | item (item : Item)
  /-- "An Inner List is an array of zero or more Items" (RFC 9651, 3.1.1). -/
  | inner (items : List Item) (parameters : Parameters)
deriving DecidableEq, Repr

/-- "There are three top-level types that an HTTP field can be defined as: Lists, Dictionaries, and Items" (RFC 9651, 3). -/
inductive Kind where
  | list | dictionary | item
deriving DecidableEq, Repr

/-- The value of a field. A list and a dictionary without members are what a field has that is not there: "fields defined as
Lists have a default empty value" (RFC 9651, 3.1), and dictionaries too (RFC 9651, 3.2). -/
inductive Value where
  | list (members : List Member)
  | dictionary (members : Map Member)
  | item (item : Item)
deriving DecidableEq, Repr

/-! ## Characters -/

/-- `lcalpha` (RFC 9651, C). -/
def isLower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- What a key can have: `lcalpha, DIGIT, "_", "-", ".", or "*"` (RFC 9651, 4.1.1.3). -/
def isOfKey (c : Char) : Bool := isLower c || c.isDigit || ['_', '-', '.', '*'].contains c

/-- `ALPHA` (RFC 5234, B.1). -/
def isAlpha (c : Char) : Bool := isLower c || 'A' ≤ c && c ≤ 'Z'

/-- `tchar` (RFC 9110, 5.6.2). -/
def isTchar (c : Char) : Bool := isAlpha c || c.isDigit || "!#$%&'*+-.^_`|~".toList.contains c

/-- What a token can have: `tchar, ":", or "/"` (RFC 9651, 4.1.7). -/
def isOfToken (c : Char) : Bool := isTchar c || c == ':' || c == '/'

/-- `VCHAR` or `SP`: "the range %x20 to %x7E" (RFC 9651, 3.3.3). -/
def isPrintable (c : Char) : Bool := ' ' ≤ c && c ≤ '~'

/-- `OWS` (RFC 9110, 5.6.3): "The parsing algorithms for both types allow tab characters, since these might be used to combine
field lines by some implementations" (RFC 9651, 4.2). -/
def isOws (c : Char) : Bool := c == ' ' || c == '\t'

/-! ## Writing -/

/-- Serializing a Key (RFC 9651, 4.1.1.3). -/
def writeKey (key : String) : Option String := do
  guard (key.toList.all isOfKey)
  guard (key.toList.head?.any fun c => isLower c || c == '*')
  return key

/-- Serializing an Integer (RFC 9651, 4.1.4). -/
def writeInteger (value : Int) : Option String := do
  guard (value.natAbs ≤ 999999999999999)
  return (if value < 0 then "-" else "") ++ toString value.natAbs

/-- The integer that is nearest, and the even one of two. -/
def roundEven (value : Rat) : Int :=
  let below := value.floor
  let part := value - below
  if part < 1 / 2 then below
  else if 1 / 2 < part then below + 1
  else if below % 2 = 0 then below else below + 1

/-- As many digits as this. -/
def digits (count n : Nat) : List Char :=
  (List.range count).reverse.map fun i => Nat.digitChar (n / 10 ^ i % 10)

/-- Serializing a Decimal (RFC 9651, 4.1.5): with three digits behind the point at most, "rounding the final digit to the
nearest value, or to the even value if it is equidistant", and at least one. -/
def writeDecimal (value : Rat) : Option String := do
  let thousandths := roundEven (value * 1000)
  let whole := thousandths.natAbs / 1000
  let part := thousandths.natAbs % 1000
  guard (whole < 10 ^ 12)
  let last := if part = 0 then ['0'] else ((digits 3 part).reverse.dropWhile (· == '0')).reverse
  return (if thousandths < 0 then "-" else "") ++ toString whole ++ "." ++ String.ofList last

/-- Serializing a String (RFC 9651, 4.1.6). -/
def writeString (value : String) : Option String := do
  guard (value.toList.all isPrintable)
  let escaped := value.toList.flatMap fun c => if c == '\\' || c == '"' then ['\\', c] else [c]
  return "\"" ++ String.ofList escaped ++ "\""

/-- Serializing a Token (RFC 9651, 4.1.7). -/
def writeToken (value : String) : Option String := do
  let c :: rest := value.toList | none
  guard ((isAlpha c || c == '*') && rest.all isOfToken)
  return value

/-- Serializing a Byte Sequence (RFC 9651, 4.1.8). -/
def writeBytes (value : Bytes) : String :=
  ":" ++ String.ofList (Base64.write value.toList) ++ ":"

/-- Serializing a Boolean (RFC 9651, 4.1.9). -/
def writeBoolean (value : Bool) : String :=
  if value then "?1" else "?0"

/-- Serializing a Date (RFC 9651, 4.1.10). -/
def writeDate (seconds : Int) : Option String := do
  return "@" ++ (← writeInteger seconds)

/-- Two digits of sixteen, "with any alphabetic characters converted to lowercase" (RFC 9651, 4.1.11). -/
def hexOf (byte : UInt8) : List Char :=
  [Nat.digitChar (byte.toNat / 16), Nat.digitChar (byte.toNat % 16)]

/-- Serializing a Display String (RFC 9651, 4.1.11). -/
def writeDisplay (value : String) : String :=
  let encoded := value.toUTF8.toList.flatMap fun byte =>
    let c := Char.ofNat byte.toNat
    if c == '%' || c == '"' || !isPrintable c then '%' :: hexOf byte else [c]
  "%\"" ++ String.ofList encoded ++ "\""

/-- Serializing a Bare Item (RFC 9651, 4.1.3.1). -/
def writeBare : Bare → Option String
  | .integer value => writeInteger value
  | .decimal value => writeDecimal value
  | .string value => writeString value
  | .token value => writeToken value
  | .bytes value => some (writeBytes value)
  | .boolean value => some (writeBoolean value)
  | .date seconds => writeDate seconds
  | .display value => some (writeDisplay value)

/-- Serializing Parameters (RFC 9651, 4.1.1.2): "Parameters whose value is Boolean (see Section 3.3.6) true MUST omit that
value when serialized" (RFC 9651, 3.1.2). -/
def writeParameters (parameters : Parameters) : Option String := do
  let all ← parameters.mapM fun (key, value) => do
    let key ← writeKey key
    if value = .boolean true then return ";" ++ key
    return ";" ++ key ++ "=" ++ (← writeBare value)
  return String.join all

/-- Serializing an Item (RFC 9651, 4.1.3). -/
def writeItem (item : Item) : Option String := do
  return (← writeBare item.bare) ++ (← writeParameters item.parameters)

/-- Serializing an Inner List (RFC 9651, 4.1.1.1), or an item. -/
def writeMember : Member → Option String
  | .item item => writeItem item
  | .inner items parameters => do
    return "(" ++ " ".intercalate (← items.mapM writeItem) ++ ")" ++ (← writeParameters parameters)

/-- Serializing a List (RFC 9651, 4.1.1). -/
def writeList (members : List Member) : Option String := do
  return ", ".intercalate (← members.mapM writeMember)

/-- Serializing a Dictionary (RFC 9651, 4.1.2): "Members whose value is Boolean (see Section 3.3.6) true MUST omit that value
when serialized" (RFC 9651, 3.2), and then their parameters follow the key. -/
def writeDictionary (members : Map Member) : Option String := do
  let all ← members.mapM fun (key, member) => do
    let key ← writeKey key
    match member with
    | .item { bare := .boolean true, parameters } => return key ++ (← writeParameters parameters)
    | member => return key ++ "=" ++ (← writeMember member)
  return ", ".intercalate all

/-- Serializing Structured Fields (RFC 9651, 4.1): the value of the field, or that there is no field at all, for a list or a
dictionary without members. `none` is a failure. -/
def write (value : Value) : Option (Option Bytes) :=
  match value with
  | .list [] | .dictionary [] => some none
  | .list members => (writeList members).map fun text => some text.toUTF8
  | .dictionary members => (writeDictionary members).map fun text => some text.toUTF8
  | .item item => (writeItem item).map fun text => some text.toUTF8

/-! ## Reading

Each function gives what it read and the rest of the text. The loops end when the text does: `fuel` is its length, and each turn
takes something of it away. -/

/-- Parsing a Key (RFC 9651, 4.2.3.3). -/
def readKey (input : List Char) : Option (String × List Char) := do
  guard (input.head?.any fun c => isLower c || c == '*')
  let (own, rest) := input.span isOfKey
  return (String.ofList own, rest)

/-- The number that digits are. -/
def numberOf (own : List Char) : Nat :=
  own.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- Parsing an Integer or Decimal (RFC 9651, 4.2.4): fifteen digits at most, or twelve, a point, and one to three more. -/
def readNumber (input : List Char) : Option (Bare × List Char) := do
  let (sign, input) : Int × List Char := match input with
    | '-' :: rest => (-1, rest)
    | _ => (1, input)
  let (whole, rest) := input.span Char.isDigit
  guard !whole.isEmpty
  match rest with
  | '.' :: rest =>
    let (part, rest) := rest.span Char.isDigit
    guard (whole.length ≤ 12 && !part.isEmpty && part.length ≤ 3)
    return (.decimal (mkRat (sign * numberOf (whole ++ part)) (10 ^ part.length)), rest)
  | _ =>
    guard (whole.length ≤ 15)
    return (.integer (sign * numberOf whole), rest)

/-- Parsing a String (RFC 9651, 4.2.5), behind the first quotation mark: "only DQUOTE and "\" can be escaped; other characters
after "\" MUST cause parsing to fail" (RFC 9651, 3.3.3). -/
def readString : List Char → Option (List Char × List Char)
  | [] | ['\\'] => none
  | '"' :: rest => some ([], rest)
  | '\\' :: c :: rest =>
    if c == '"' || c == '\\' then (readString rest).map fun (own, rest) => (c :: own, rest) else none
  | c :: rest =>
    if isPrintable c then (readString rest).map fun (own, rest) => (c :: own, rest) else none

/-- Parsing a Token (RFC 9651, 4.2.6). -/
def readToken (input : List Char) : Option (String × List Char) := do
  guard (input.head?.any fun c => isAlpha c || c == '*')
  let (own, rest) := input.span isOfToken
  return (String.ofList own, rest)

/-- Parsing a Byte Sequence (RFC 9651, 4.2.7), behind the first colon. -/
def readBytes (input : List Char) : Option (Bytes × List Char) := do
  let (own, rest) := input.span (· != ':')
  let ':' :: rest := rest | none
  return (⟨(← Base64.read own).toArray⟩, rest)

/-- Parsing a Boolean (RFC 9651, 4.2.8), behind the question mark. -/
def readBoolean : List Char → Option (Bool × List Char)
  | '1' :: rest => some (true, rest)
  | '0' :: rest => some (false, rest)
  | _ => none

/-- Parsing a Date (RFC 9651, 4.2.9), behind the `@`. -/
def readDate (input : List Char) : Option (Int × List Char) := do
  let (.integer seconds, rest) ← readNumber input | none
  return (seconds, rest)

/-- A digit of sixteen, "in 0-9 or lowercase a-f" (RFC 9651, 4.2.10). -/
def hexValue? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none

/-- Parsing a Display String (RFC 9651, 4.2.10), behind `%"`: the bytes up to the next quotation mark. -/
def readEncoded : List Char → Option (List UInt8 × List Char)
  | [] | ['%'] | ['%', _] => none
  | '"' :: rest => some ([], rest)
  | '%' :: a :: b :: rest => do
    let octet := (← hexValue? a) * 16 + (← hexValue? b)
    let (own, rest) ← readEncoded rest
    return (UInt8.ofNat octet :: own, rest)
  | c :: rest => do
    guard (isPrintable c)
    let (own, rest) ← readEncoded rest
    return (UInt8.ofNat c.toNat :: own, rest)

/-- Parsing a Bare Item (RFC 9651, 4.2.3.1): its first character says of which type it is. -/
def readBare : List Char → Option (Bare × List Char)
  | '"' :: rest => do
    let (own, rest) ← readString rest
    return (.string (String.ofList own), rest)
  | ':' :: rest => (readBytes rest).map fun (own, rest) => (.bytes own, rest)
  | '?' :: rest => (readBoolean rest).map fun (own, rest) => (.boolean own, rest)
  | '@' :: rest => (readDate rest).map fun (own, rest) => (.date own, rest)
  | '%' :: '"' :: rest => do
    let (own, rest) ← readEncoded rest
    return (.display (← String.fromUTF8? ⟨own.toArray⟩), rest)
  | c :: rest =>
    if c == '-' || c.isDigit then readNumber (c :: rest)
    else (readToken (c :: rest)).map fun (own, rest) => (.token own, rest)
  | [] => none

/-- Parsing Parameters (RFC 9651, 4.2.3.2): "when duplicate parameter keys are encountered, all but the last instance are
ignored". -/
def readParameters (fuel : Nat) (parameters : Parameters) (input : List Char) : Option (Parameters × List Char) :=
  match fuel, input with
  | fuel + 1, ';' :: rest => do
    let (key, rest) ← readKey (rest.dropWhile (· == ' '))
    match rest with
    | '=' :: rest =>
      let (value, rest) ← readBare rest
      readParameters fuel (parameters.set key value) rest
    | _ => readParameters fuel (parameters.set key (.boolean true)) rest
  | _, _ => some (parameters, input)

/-- Parsing an Item (RFC 9651, 4.2.3). -/
def readItem (input : List Char) : Option (Item × List Char) := do
  let (bare, rest) ← readBare input
  let (parameters, rest) ← readParameters rest.length [] rest
  return ({ bare, parameters }, rest)

/-- Parsing an Inner List (RFC 9651, 4.2.1.2), behind the first parenthesis. -/
def readInner (fuel : Nat) (input : List Char) : Option (List Item × List Char) :=
  match fuel, input.dropWhile (· == ' ') with
  | _, ')' :: rest => some ([], rest)
  | fuel + 1, input => do
    let (item, rest) ← readItem input
    guard (rest.head?.any fun c => c == ' ' || c == ')')
    let (more, rest) ← readInner fuel rest
    return (item :: more, rest)
  | 0, _ => none

/-- Parsing an Item or Inner List (RFC 9651, 4.2.1.1). -/
def readMember : List Char → Option (Member × List Char)
  | '(' :: rest => do
    let (items, rest) ← readInner rest.length rest
    let (parameters, rest) ← readParameters rest.length [] rest
    return (.inner items parameters, rest)
  | input => (readItem input).map fun (item, rest) => (.item item, rest)

/-- What stands behind a member: nothing, or a comma and another member. "If input_string is empty, there is a trailing comma;
fail parsing" (RFC 9651, 4.2.1; RFC 9651, 4.2.2). -/
def readComma (input : List Char) : Option (List Char) :=
  match input.dropWhile isOws with
  | [] => some []
  | ',' :: rest =>
    let rest := rest.dropWhile isOws
    if rest.isEmpty then none else some rest
  | _ => none

/-- Parsing a List (RFC 9651, 4.2.1). -/
def readList (fuel : Nat) (input : List Char) : Option (List Member) :=
  match fuel, input with
  | _, [] => some []
  | fuel + 1, input => do
    let (member, rest) ← readMember input
    return member :: (← readList fuel (← readComma rest))
  | 0, _ => none

/-- Parsing a Dictionary (RFC 9651, 4.2.2): "when duplicate Dictionary keys are encountered, all but the last instance are
ignored". -/
def readDictionary (fuel : Nat) (members : Map Member) (input : List Char) : Option (Map Member) :=
  match fuel, input with
  | _, [] => some members
  | fuel + 1, input => do
    let (key, rest) ← readKey input
    let (member, rest) ← match rest with
      | '=' :: rest => readMember rest
      | _ => (readParameters rest.length [] rest).map fun (parameters, rest) =>
        (.item { bare := .boolean true, parameters }, rest)
    readDictionary fuel (members.set key member) (← readComma rest)
  | 0, _ => none

/-- Parsing Structured Fields (RFC 9651, 4.2). There is no limit for how many members, parameters or characters there are: the
text only says how many a parser has to take at least. -/
def read (kind : Kind) (bytes : Bytes) : Option Value := do
  guard (bytes.toList.all (· < 128))
  let input := (bytes.toList.map fun byte => Char.ofNat byte.toNat).dropWhile (· == ' ')
  match kind with
  | .list => return .list (← readList input.length input)
  | .dictionary => return .dictionary (← readDictionary input.length [] input)
  | .item =>
    let (item, rest) ← readItem input
    guard (rest.all (· == ' '))
    return .item item

/-- The value of a field from all of its lines: "parsers MUST combine all field lines in the same section (header or trailer)
that case-insensitively match the field name into one comma-separated field-value" (RFC 9651, 4.2). -/
def readLines (kind : Kind) (lines : List Bytes) : Option Value :=
  read kind (joined lines)
where
  joined : List Bytes → Bytes
    | [] => .empty
    | [a] => a
    | a :: more => a ++ ", ".toUTF8 ++ joined more

/-- What a field means, by its own definition: "When field-specific constraints are violated, the entire field is also ignored,
unless the field definition defines other handling requirements" (RFC 9651, 2.2). -/
def readAs {α : Type} (kind : Kind) (own : Value → Option α) (lines : List Bytes) : Option α :=
  readLines kind lines >>= own

end Net.Structured
