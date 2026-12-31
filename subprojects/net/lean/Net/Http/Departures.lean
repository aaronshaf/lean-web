import Net.Http.Message

/-!
# What stacks do otherwise with HTTP/1.1

The reference goes by RFC 9112, and what that text leaves open is in `Reader`. What a stack does although the text says
something else, or is stricter than the text has to be, has a field here with the stack that does it (spec 069 FR22), and
`docs/disagreements.md` has the same list for people. The values of a stack are in its profile, `Net.Node` for one.
-/

namespace Net.Http1

open Net.Http

/-- What a stack does otherwise than the reference with the responses of a server. -/
structure Departures where
  /-- Empty lines before a response are skipped. RFC 9112, 2.2 asks that only of a server, before a request: llhttp. -/
  skipsLinesBefore : Bool := false
  /-- No other versions can be read. "A recipient that receives a message with a major version number that it implements and a
  minor version number higher than what it implements SHOULD process the message as if it were in the highest minor version
  within that major version" (RFC 9110, 6.2), but llhttp refuses 1.2. -/
  versions : Option (List Version) := none
  /-- A line that begins with white space is an error, where a user agent "MUST replace each received obs-fold with one or more
  SP octets" (RFC 9112, 5.2): llhttp. -/
  refusesFolds : Bool := false
  /-- A value with any control character is an error, also with one that "recipients MAY retain" (RFC 9110, 5.5): llhttp. -/
  refusesControls : Bool := false
  /-- Behind the size of a chunk is nothing but extensions, `;` and a token, with `=` and a token or a quoted string at times.
  White space between these, which "[a] recipient MUST parse" (RFC 9110, 5.6.3), is an error: llhttp. -/
  checksExtensions : Bool := false
  /-- The largest number that a length or the size of a chunk may be. One has to "anticipate potentially large decimal numerals
  and prevent parsing errors due to integer conversion overflows" (RFC 9110, 8.6), and the same of the size of a chunk: llhttp
  counts in 64 bits, and refuses what is larger. -/
  mostLength : Option Nat := none
  /-- The names and values of a head, with the white space behind a value, and its phrase have fewer bytes than this together,
  and those of a trailer section too: Node. -/
  mostHead : Option Nat := none
  /-- The names and values in the extensions of one chunk have no more bytes than this: Node, where RFC 9112, 7.1.1 asks a
  server for such a limit. -/
  mostExtensions : Option Nat := none
  /-- Only so many fields of a head and its trailers are told, the first ones: Node. -/
  mostFields : Option Nat := none
  /-- The fields about the length have to be right in responses that have no content, whatever they say (RFC 9112, 6.3), and in
  trailers: llhttp. -/
  checksAllLengths : Bool := false
  /-- A `Transfer-Encoding` with nothing in it is an error, though a list can be empty for who reads it (RFC 9110, 5.6.1.2):
  llhttp. -/
  refusesNoCoding : Bool := false
  /-- What stands between two commas of `Transfer-Encoding` and `Connection` is an item, also inside of a quoted string (RFC
  9110, 5.6.1), and a coding with parameters is another one than that without, where these "SHOULD be treated as an error" (RFC
  9112, 7.1): llhttp. -/
  splitsAnywhere : Bool := false
  /-- With nothing behind its last comma, `Transfer-Encoding` ends with a coding that nobody knows, where a recipient "MUST
  parse and ignore a reasonable number of empty list elements" (RFC 9110, 5.6.1.2): llhttp. -/
  countsEmptyCoding : Bool := false
  /-- `close` is there in `Connection` also when it has white space and something more behind it, which is no `token` (RFC 9110,
  7.6.1): llhttp, and only so for `close`. -/
  closesLoosely : Bool := false
  /-- Chunks are read in a message of HTTP/1.0, whose framing one has to treat as faulty (RFC 9112, 6.1): llhttp. -/
  readsOldChunks : Bool := false
  /-- `keep-alive` counts and `close` beside it does not in every version with a 0 in it, where `close` always counts (RFC 9112,
  9.3): llhttp. -/
  prefersKeepAlive : Bool := false
  /-- `Proxy-Connection` counts as `Connection`, which no text has defined (RFC 9112, C.2.2): llhttp. -/
  takesProxyConnection : Bool := false
  /-- The connection ends behind a response to `HEAD` where it would behind one to `GET`, though the first has no content (RFC
  9112, 6.3): llhttp. -/
  closesBehindHead : Bool := false
  /-- Nothing is read behind an interim response behind which the connection would not go on, though the final one still has to
  come (RFC 9110, 15.2): llhttp. -/
  endsBehindInterim : Bool := false
  /-- The version that a server had in its last response is not kept, so that a request in chunks goes to one that has said
  HTTP/1.0, where one has to know that "the server will handle HTTP/1.1 requests" (RFC 9112, 6.1): Node. -/
  forgetsVersion : Bool := false
  /-- A connection on which the client has said `close` has another request when the server does not end it, though a client
  that sends that "MUST NOT send further requests on that connection" (RFC 9112, 9.6): Node. -/
  forgetsClose : Bool := false
  /-- Any byte that comes while no request waits ends the connection, also CRLF, "which can be discarded" (RFC 9112, 9.2):
  Node. -/
  endsWhenIdle : Bool := false
  /-- Every response to `CONNECT` is the last of HTTP, also an interim one and one that is not successful, after which "the
  tunnel has not yet been formed" (RFC 9110, 9.3.6): Node. -/
  alwaysTunnels : Bool := false
  /-- A `101` that names no protocol in `Upgrade`, or does not list that field in `Connection`, is a final response without
  content, and bytes that came with it are thrown away (RFC 9110, 15.2.2): Node. -/
  needsUpgrade : Bool := false
deriving DecidableEq, Repr

/-- Where one is in the extensions of a chunk: behind `;`, in a name, in a value, in a quoted string, behind its `\`, or behind
it. -/
inductive Extension where
  | start | name | value | quoted | escaped | closed
deriving DecidableEq

def Extension.step : Extension → UInt8 → Option Extension
  | .start, b | .name, b => if isTchar b then some .name else if b == 0x3b then some .start else if b == 0x3d then some .value
      else none
  | .value, b => if isTchar b then some .value else if b == 0x3b then some .start else if b == 0x22 then some .quoted else none
  | .quoted, b => if b == 0x22 then some .closed else if b == 0x5c then some .escaped else if isOfValue b then some .quoted
      else none
  | .escaped, b => if isOfValue b then some .quoted else none
  | .closed, b => if b == 0x3b then some .start else none

/-- How many bytes the names and the values have in what stands behind the size of a chunk, when that is something that
`checksExtensions` lets pass. -/
def extensions? : List UInt8 → Option Nat
  | [] => some 0
  | b :: own => do
    guard (b == 0x3b)
    let step (now : Extension × Nat) (b : UInt8) : Option (Extension × Nat) := do
      let next ← now.1.step b
      let isBetween := next == .start || next == .value && now.1 != .value
      return (next, if isBetween then now.2 else now.2 + 1)
    let (at_, size) ← own.foldlM step (.start, 0)
    guard ([.name, .value, .closed].contains at_)
    return size

/-- How many bytes the names, the values with the white space behind them, and the phrase have in the lines of a head or a
trailer section. -/
def sizeOfHead (isTrailers : Bool) (bytes : List UInt8) : Nat :=
  let lines := bytes.splitOn 0x0a |>.map fun line => (line.reverse.dropWhile (· == 0x0d)).reverse
  let phrase := if isTrailers then 0 else (lines.head?.map fun line => ((line.dropWhile (· != 0x20)).drop 5).length).getD 0
  let fields := if isTrailers then lines else lines.drop 1
  phrase + (fields.map fun line => ((line.takeWhile (· != 0x3a)) ++
    ((line.dropWhile (· != 0x3a)).drop 1).dropWhile isBlank).length).sum

/-- Whether a line in some bytes goes on with the one before it, by the white space that it begins with. -/
def hasFold : List UInt8 → Bool
  | a :: b :: own => a == 0x0a && isBlank b || hasFold (b :: own)
  | _ => false

end Net.Http1
