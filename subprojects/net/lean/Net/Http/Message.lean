import Net.Wire.Codec

/-!
# Messages of HTTP

What every version of HTTP says in its own way: a message with its control data, its fields, its content and its trailers (RFC
9110, 6), and what a field is (RFC 9110, 5).
-/

namespace Net.Http

/-- One line of fields: "Field sections are composed of any number of "field lines", each with a "field name" (see Section 5.1)
identifying the field, and a "field line value" that conveys data for that instance of the field" (RFC 9110, 5.2). -/
structure Field where
  name : Bytes
  value : Bytes
deriving DecidableEq, Repr, Inhabited

/-- Lines of fields in their order: "The "header section" of a message consists of a sequence of header field lines" (RFC 9110,
6.3). -/
abbrev Fields := List Field

/-- One byte in lower case, where it is a letter of US-ASCII. -/
def lowerByte (b : UInt8) : UInt8 :=
  if 'A'.toNat ≤ b.toNat ∧ b.toNat ≤ 'Z'.toNat then b + 32 else b

/-- Bytes in lower case. -/
def lower (own : Bytes) : Bytes :=
  ⟨own.data.map lowerByte⟩

/-- Whether two names are the same: "Field names are case-insensitive" (RFC 9110, 5.1). -/
def sameName (a b : Bytes) : Bool :=
  lower a == lower b

/-- A field from its texts. -/
def field (name value : String) : Field :=
  { name := name.toUTF8, value := value.toUTF8 }

/-- A byte that is white space in a field: `OWS = *( SP / HTAB )` (RFC 9110, 5.6.3). -/
def isBlank (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09

/-- Without the white space around it: "A field value does not include leading or trailing whitespace. When a specific version
of HTTP allows such whitespace to appear in a message, a field parsing implementation MUST exclude such whitespace prior to
evaluating the field value" (RFC 9110, 5.5). -/
def trim (own : Bytes) : Bytes :=
  ⟨(((own.toList.dropWhile isBlank).reverse.dropWhile isBlank).reverse).toArray⟩

/-- What stands between the lines of one field when they are put together: "For consistency, use comma SP" (RFC 9110, 5.3). -/
def commaSpace : Bytes := ", ".toUTF8

/-- Texts with something between them. -/
def join (between : Bytes) : List Bytes → Bytes
  | [] => .empty
  | [a] => a
  | a :: more => a ++ between ++ join between more

namespace Fields

/-- The values of all lines with a name, in their order. -/
def values (fields : Fields) (name : String) : List Bytes :=
  (fields.filter fun own => sameName own.name name.toUTF8).map (·.value)

/-- Whether there is one with this name. -/
def has (fields : Fields) (name : String) : Bool :=
  fields.any fun own => sameName own.name name.toUTF8

/-- The value of a field: "When a field name is only present once in a section, the combined "field value" for that field
consists of the corresponding field line value. When a field name is repeated within a section, its combined field value
consists of the list of corresponding field line values within that section, concatenated in order, with each field line value
separated by a comma" (RFC 9110, 5.2; RFC 9110, 5.3). -/
def value? (fields : Fields) (name : String) : Option Bytes :=
  match values fields name with
  | [] => none
  | all => some (join commaSpace all)

/-- The value of `Set-Cookie`, whose lines nobody may put together: it has no form as a list, and is a case of its own (RFC 9110, 5.3). -/
def cookies (fields : Fields) : List Bytes :=
  values fields "Set-Cookie"

/-- Without the fields that have one of these names. -/
def without (fields : Fields) (names : List String) : Fields :=
  fields.filter fun own => !names.any fun name => sameName own.name name.toUTF8

/-- With one field more, at the end. -/
def add (fields : Fields) (name value : String) : Fields :=
  fields ++ [field name value]

/-- With this value for a name: it takes the place of the first line that has it, and the others go. Where there is none, the
field comes to the end. -/
def set (fields : Fields) (own : Field) : Fields :=
  match fields with
  | [] => [own]
  | a :: more => if sameName a.name own.name then own :: more.filter fun b => !sameName b.name own.name else a :: set more own

end Fields

/-- A version of HTTP: "HTTP's version number consists of two decimal digits separated by a "." (period or decimal point). […]
The first digit (major version) indicates the messaging syntax, whereas the second digit (minor version) indicates the highest
minor version within that major version to which the sender is conformant" (RFC 9110, 2.5). "Every HTTP message has a protocol
version" (RFC 9110, 6.2). -/
structure Version where
  major : Nat
  /-- "When a major version of HTTP does not define any minor versions, the minor version "0" is implied" (RFC 9110, 2.5). -/
  minor : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- As which version a message is read: "A recipient that receives a message with a major version number that it implements and
a minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version
within that major version to which the recipient is conformant" (RFC 9110, 6.2). `own` are the versions that the recipient
has. -/
def Version.processed (own : List Version) (received : Version) : Option Version :=
  let same := own.filter fun version => version.major == received.major
  if same.isEmpty then none
  else some { received with minor := min received.minor (same.foldl (fun most version => max most version.minor) 0) }

/-- What a client asks: "Request message control data includes a request method (Section 9), request target (Section 7.1), and
protocol version" (RFC 9110, 6.2). -/
structure Request where
  /-- "The method token is case-sensitive" (RFC 9110, 9.1). -/
  method : Bytes
  target : Bytes
  version : Version
  headers : Fields
  /-- The content, or that there is none: an empty one is something else. -/
  content : Option Bytes := none
  trailers : Fields := []
deriving DecidableEq, Repr

/-- What a server answers: "Response message control data includes a status code (Section 15), optional reason phrase, and
protocol version" (RFC 9110, 6.2). -/
structure Response where
  status : Nat
  reason : Bytes := .empty
  version : Version
  headers : Fields
  /-- "a stream of octets sent after the header section, as delineated by the message framing" (RFC 9110, 6.4). -/
  content : Bytes := .empty
  /-- "Trailer fields ought to be processed and stored separately from the fields in the header section to avoid contradicting
  message semantics known at the time the header section was complete" (RFC 9110, 6.5). -/
  trailers : Fields := []
  /-- "A message is considered "complete" when all of the octets indicated by its framing are available" (RFC 9110, 6.1). -/
  isComplete : Bool := true
deriving DecidableEq, Repr

/-! ## What bytes a name and a value can have -/

/-- `tchar` (RFC 9110, 5.6.2). -/
def isTchar (b : UInt8) : Bool :=
  let c := Char.ofNat b.toNat
  c.isAlphanum && b < 128 || "!#$%&'*+-.^_`|~".toList.contains c

/-- `token = 1*tchar` (RFC 9110, 5.6.2). The names of fields and methods are tokens (RFC 9110, 5.1 and 9.1). -/
def isToken (own : Bytes) : Bool :=
  own.size != 0 && own.toList.all isTchar

/-- `field-vchar = VCHAR / obs-text`, `SP` or `HTAB` (RFC 9110, 5.5): what a value can have in it. "A recipient SHOULD treat
other allowed octets in field content (i.e., obs-text) as opaque data." -/
def isOfValue (b : UInt8) : Bool :=
  isBlank b || 0x21 ≤ b && b ≤ 0x7e || 0x80 ≤ b

/-- Whether some bytes are a value of a field: only these bytes, and no white space around it (RFC 9110, 5.5). -/
def isValue (own : Bytes) : Bool :=
  own.toList.all isOfValue && !own.toList.head?.any isBlank && !own.toList.getLast?.any isBlank

/-- What a recipient does with a value: "Field values containing CR, LF, or NUL characters are invalid and dangerous […] a
recipient of CR, LF, or NUL within a field value MUST either reject the message or replace each of those characters with SP
before further processing or forwarding of that message. Field values containing other CTL characters are also invalid; however,
recipients MAY retain such characters for the sake of robustness" (RFC 9110, 5.5). `rejects` is the choice of a stack between
the two. -/
def receivedValue (rejects : Bool) (own : Bytes) : Option Bytes :=
  let isBad (b : UInt8) := b == 0x0d || b == 0x0a || b == 0
  if own.toList.any isBad then
    if rejects then none else some ⟨own.data.map fun b => if isBad b then 0x20 else b⟩
  else some own

end Net.Http
