import Net.Gen.Grammar.Http
import Net.Grammar.Find
import Net.Http.Message

/-!
# What the values of fields say

Lists, parameters, dates and numbers, as RFC 9110, 5.6 has them for all fields, and the fields that several parts of HTTP read.
A value is read by the rule of its own text (`Net.Grammar.Http`), and what is here says what the found parts mean.
-/

namespace Net.Http

open Net.Grammar

/-! ## Reading by a grammar -/

/-- The texts of a rule in a value that another one gives, in their order. -/
def textsOf (whole rule : Abnf) (value : Bytes) (deep : Nat := 0) : Option (List Bytes) := do
  Found.texts value rule (← whole.find value deep)

/-- The number that decimal digits are: "a recipient MUST anticipate potentially large decimal numerals and prevent parsing
errors due to integer conversion overflows or precision loss due to integer conversion" (RFC 9110, 8.6; RFC 9110, 14.1.2). A
`Nat` has no largest value. -/
def decimal? (own : Bytes) : Option Nat :=
  if own.size != 0 && own.toList.all (fun b => 0x30 ≤ b && b ≤ 0x39) then
    some (own.toList.foldl (fun n b => n * 10 + (b.toNat - 0x30)) 0)
  else none

/-- What a quoted string says: "Recipients that process the value of a quoted-string MUST handle a quoted-pair as if it were
replaced by the octet following the backslash" (RFC 9110, 5.6.4). -/
def unquoted (own : Bytes) : Bytes :=
  match own.toList with
  | 0x22 :: rest => ⟨(go rest.dropLast).toArray⟩
  | _ => own
where
  go : List UInt8 → List UInt8
    | 0x5c :: b :: more => b :: go more
    | b :: more => b :: go more
    | [] => []

/-- A string between quotation marks: "A sender SHOULD NOT generate a quoted-pair in a quoted-string except where necessary to
quote DQUOTE and backslash octets occurring within that string" (RFC 9110, 5.6.4). -/
def quoted (own : Bytes) : Bytes :=
  ⟨([0x22] ++ own.toList.flatMap (fun b => if b == 0x22 || b == 0x5c then [0x5c, b] else [b]) ++ [0x22]).toArray⟩

/-- A value as a token where it is one, and else between quotation marks: "A parameter value that matches the token production
can be transmitted either as a token or within a quoted-string. The quoted and unquoted values are equivalent" (RFC 9110,
5.6.6). -/
def written (own : Bytes) : Bytes :=
  if isToken own then own else quoted own

/-- The members of a list, without those that are empty: "A recipient MUST parse and ignore a reasonable number of empty list
elements" (RFC 9110, 5.6.1.2). A comma between quotation marks, or in the parentheses of a comment, separates nothing. -/
def members (own : Bytes) : List Bytes :=
  (go false false 0 [] own.toList).filterMap fun member =>
    let member := trim ⟨member.toArray⟩
    if member.size = 0 then none else some member
where
  go (isQuoted isEscaped : Bool) (deep : Nat) (now : List UInt8) : List UInt8 → List (List UInt8)
    | [] => [now.reverse]
    | b :: more =>
      if isEscaped then go isQuoted false deep (b :: now) more
      else if b == 0x5c && (isQuoted || deep != 0) then go isQuoted true deep (b :: now) more
      else if b == 0x22 && deep == 0 then go (!isQuoted) false deep (b :: now) more
      else if isQuoted then go true false deep (b :: now) more
      else if b == 0x28 then go false false (deep + 1) (b :: now) more
      else if b == 0x29 then go false false (deep - 1) (b :: now) more
      else if b == 0x2c && deep == 0 then now.reverse :: go false false 0 [] more
      else go false false deep (b :: now) more

/-- The members of a field that is a list, from all of its lines: what several lines of one name say is one list (RFC 9110,
5.3), and "multiple trailer field lines with the same name have the equivalent semantics as appending the multiple values as a
list of members" (RFC 9110, 6.5.2). -/
def Fields.members (fields : Fields) (name : String) : List Bytes :=
  (fields.values name).flatMap Http.members

/-- The same with every name in lower case, for a list of names that are compared without looking at case. -/
def Fields.names (fields : Fields) (name : String) : List Bytes :=
  (fields.members name).map lower

/-- Whether such a list has a name. -/
def Fields.names? (fields : Fields) (name own : String) : Bool :=
  (fields.names name).contains (lower own.toUTF8)

/-- The parts of a value between semicolons that are in no quotation. -/
def parts (own : Bytes) : List Bytes :=
  (go false false [] own.toList).map fun part => trim ⟨part.toArray⟩
where
  go (isQuoted isEscaped : Bool) (now : List UInt8) : List UInt8 → List (List UInt8)
    | [] => [now.reverse]
    | b :: more =>
      if isEscaped then go isQuoted false (b :: now) more
      else if b == 0x5c && isQuoted then go true true (b :: now) more
      else if b == 0x22 then go (!isQuoted) false (b :: now) more
      else if b == 0x3b && !isQuoted then now.reverse :: go false false [] more
      else go isQuoted false (b :: now) more

/-- A parameter: a name in lower case, for "[p]arameter names are case-insensitive", and what its value says (RFC 9110,
5.6.6). -/
abbrev Parameter := Bytes × Bytes

/-- `name=value`, also with white space around the sign: "A recipient MUST parse for such bad whitespace and remove it before
interpreting the protocol element" (RFC 9110, 5.6.3). Without a sign the value is empty. -/
def parameter (own : Bytes) : Parameter :=
  let (name, rest) := own.toList.span (· != 0x3d)
  (lower (trim ⟨name.toArray⟩), unquoted (trim ⟨(rest.drop 1).toArray⟩))

/-- A value with parameters behind it: the value itself, and these. An empty one between two semicolons is none: `parameters =
*( OWS ";" OWS [ parameter ] )` (RFC 9110, 5.6.6). -/
def withParameters (own : Bytes) : Bytes × List Parameter :=
  match parts own with
  | [] => (.empty, [])
  | first :: more => (first, (more.filter (·.size != 0)).map parameter)

/-! ## Dates -/

/-- A time: seconds since the beginning of 1970, without leap seconds. "An HTTP-date value represents time as an instance of
Coordinated Universal Time (UTC)" (RFC 9110, 5.6.7). -/
abbrev Time := Int

/-- The names of the months. -/
def months : List String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

/-- The names of the days, from the first one of 1970, which was a Thursday. -/
def days : List String :=
  ["Thu", "Fri", "Sat", "Sun", "Mon", "Tue", "Wed"]

/-- How many days there are from the beginning of 1970 to a day, by the calendar of Gregory: 146097 days are 400 years. The
months count from March, so that the day of a leap year is the last one. -/
def dayNumber (year month day : Int) : Int :=
  let y := if month ≤ 2 then year - 1 else year
  let era := y.fdiv 400
  let ofEra := y - era * 400
  let ofYear := (153 * (month + (if month > 2 then -3 else 9)) + 2) / 5 + day - 1
  era * 146097 + ofEra * 365 + ofEra / 4 - ofEra / 100 + ofYear - 719468

/-- The year, the month and the day of a number of days. -/
def dateOf (days : Int) : Int × Int × Int :=
  let z := days + 719468
  let era := z.fdiv 146097
  let ofEra := z - era * 146097
  let year := (ofEra - ofEra / 1460 + ofEra / 36524 - ofEra / 146096) / 365
  let ofYear := ofEra - (365 * year + year / 4 - year / 100)
  let m := (5 * ofYear + 2) / 153
  let day := ofYear - (153 * m + 2) / 5 + 1
  let month := if m < 10 then m + 3 else m - 9
  (year + era * 400 + (if month ≤ 2 then 1 else 0), month, day)

/-- A date in one of its three forms: "A recipient that parses a timestamp value in an HTTP field MUST accept all three
HTTP-date formats" (RFC 9110, 5.6.7). `isLenient` compares without looking at case, as a cache should (RFC 9111, 4.2). `now` is
for a year of two digits: "Recipients of a timestamp value in rfc850-date format, which uses a two-digit year, MUST interpret a
timestamp that appears to be more than 50 years in the future as representing the most recent year in the past that had the same
last two digits." The day is one that its month has and the time one that a day has, for they "are the same as those defined for
the Internet Message Format" (RFC 9110, 5.6.7), where a minute can have a second 60 (RFC 5322, 3.3). -/
def readDate (now : Time) (value : Bytes) (isLenient : Bool := false) : Option Time := do
  let value := if isLenient then canonical value else value
  let found ← Http.HTTP_date.find value
  let one (rule : Abnf) : Option Bytes := do (← Found.texts value rule found).head?
  let number (rule : Abnf) : Option Nat := do decimal? (trim (← one rule))
  let month ← months.findIdx? (·.toUTF8 == (← one Http.month))
  let day ← match one Http.day with
    | some day => decimal? day
    | none => do decimal? (trim ((← one Http.date3).extract 4 6))
  let (hour, minute, second) := (← number Http.hour, ← number Http.minute, ← number Http.second)
  guard (hour < 24 && minute < 60 && second ≤ 60)
  let time := hour * 3600 + minute * 60 + second
  let at_ (year : Int) : Time := dayNumber year (month + 1) day * 86400 + time
  -- Whether the month has this day: the day that has its number is it again.
  let isDay (year : Int) : Bool := dateOf (dayNumber year (month + 1) day) == (year, (month + 1 : Int), (day : Int))
  match number Http.year with
  | some year => if isDay year then return at_ year else none
  | none =>
    let short ← decimal? ((← one Http.date2).extract 7 9)
    let (thisYear, _, _) := dateOf (now.fdiv 86400)
    let year := thisYear - thisYear % 100 + 100 + short
    -- The last year with these two digits that is not more than 50 years ahead: this day and time 50 years from now.
    let limit := let (_, month, day) := dateOf (now.fdiv 86400)
      dayNumber (thisYear + 50) month day * 86400 + now.fmod 86400
    let own ← [year, year - 100, year - 200].find? fun year => at_ year ≤ limit
    if isDay own then return at_ own else none
where
  /-- Names in the case that the grammar has. -/
  canonical (value : Bytes) : Bytes :=
    let names := (["Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday", "Sunday", "GMT"] ++ months ++ days).map
      fun name =>
      (lower name.toUTF8, name.toUTF8)
    let isLetter (b : UInt8) : Bool := 0x61 ≤ lowerByte b && lowerByte b ≤ 0x7a
    let rec words (fuel : Nat) (own : List UInt8) : List UInt8 :=
      match fuel, own with
      | 0, _ | _, [] => own
      | fuel + 1, b :: more =>
        if isLetter b then
          let (word, rest) := (b :: more).span isLetter
          let word : Bytes := ⟨word.toArray⟩
          ((names.lookup (lower word)).getD word).toList ++ words fuel rest
        else b :: words fuel more
    ⟨(words value.size value.toList).toArray⟩

/-- Two digits, or as many as `count`. -/
def digits (count n : Nat) : String :=
  String.ofList ((List.range count).reverse.map fun i => Nat.digitChar (n / 10 ^ i % 10))

/-- A date as a sender has to write it: "When a sender generates a field that contains one or more timestamps defined as
HTTP-date, the sender MUST generate those timestamps in the IMF-fixdate format" (RFC 9110, 5.6.7). -/
def writeDate (time : Time) : Bytes :=
  let day := time.fdiv 86400
  let second := (time - day * 86400).toNat
  let (year, month, date) := dateOf day
  let name := days.getD (day.fmod 7).toNat ""
  (name ++ ", " ++ digits 2 date.toNat ++ " " ++ months.getD (month.toNat - 1) "" ++ " " ++ digits 4 year.toNat ++ " " ++
    digits 2 (second / 3600) ++ ":" ++ digits 2 (second / 60 % 60) ++ ":" ++ digits 2 (second % 60) ++ " GMT").toUTF8

/-! ## The length of the content -/

/-- What `Content-Length` says: a number, or that there is none, or that it is wrong. "Any Content-Length field value greater
than or equal to zero is valid" (RFC 9110, 8.6). Of a list with the same number several times "a recipient […] MAY either reject
the message as invalid or replace that invalid field value with a single instance of the decimal value": `isStrict` is the
choice of a stack. -/
def contentLength (isStrict : Bool) (fields : Fields) : Option (Option Nat) :=
  match fields.value? "Content-Length" with
  | none => some none
  | some value =>
    match decimal? value with
    | some n => some (some n)
    | none =>
      if isStrict then none
      else match (members value).map decimal? with
        | some n :: more => if more.all (· == some n) then some (some n) else none
        | _ => none

/-! ## What concerns one connection only -/

/-- The options of `Connection`: "Connection options are case-insensitive" (RFC 9110, 7.6.1). -/
def connectionOptions (fields : Fields) : List Bytes :=
  fields.names "Connection"

/-- The fields that concern one connection only although nobody lists them: `Proxy-Connection`, `Keep-Alive`, `TE`,
`Transfer-Encoding` and `Upgrade` (RFC 9110, 7.6.1). -/
def connectionFields : List String :=
  ["Connection", "Proxy-Connection", "Keep-Alive", "TE", "Transfer-Encoding", "Upgrade"]

/-- The fields of a message that say something to whoever receives it: "a connection-specific field received without a
corresponding connection option usually indicates that the field has been improperly forwarded by an intermediary and ought to
be ignored by the recipient" (RFC 9110, 7.6.1). `Transfer-Encoding` has no option of its own, for the framing of the message is
what it says, and that has been read. -/
def heardFields (fields : Fields) : Fields :=
  let options := connectionOptions fields
  fields.filter fun own => !["Proxy-Connection", "Keep-Alive", "TE", "Upgrade"].any (sameName own.name ·.toUTF8) ||
    options.contains (lower own.name)

/-- With the options that its own fields need: "When a field aside from Connection is used to supply control information for or
about the current connection, the sender MUST list the corresponding field name within the Connection header field" (RFC 9110,
7.6.1); a sender of `TE` has to list that (RFC 9110, 10.1.4), and one of `Upgrade` too (RFC 9110, 7.8). -/
def withConnectionOptions (fields : Fields) : Fields :=
  let needed := ["Keep-Alive", "TE", "Upgrade"].filter fun name =>
    fields.has name && !(connectionOptions fields).contains (lower name.toUTF8)
  if needed.isEmpty then fields
  else
    let options := (fields.members "Connection").map id ++ needed.map String.toUTF8
    fields.set { name := "Connection".toUTF8, value := join commaSpace options }

end Net.Http
