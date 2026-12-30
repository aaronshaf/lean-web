import Net.Gen.Registries.Http
import Net.Http.Fields

/-!
# Methods and status codes

What the methods and status codes of RFC 9110 mean, from the registries that it has (`Net.Http.Registry`), and what a response
has by them.
-/

namespace Net.Http

/-! ## Methods -/

/-- Whether a method is safe: "Of the request methods defined by this specification, the GET, HEAD, OPTIONS, and TRACE methods
are defined to be safe" (RFC 9110, 9.2.1). One that nobody defines here is not known to be. The names are compared byte by byte
(RFC 9110, 9.1). -/
def isSafe (method : Bytes) : Bool :=
  Registry.methods.any fun (name, safe, _) => safe && name.toUTF8 == method && name != "*"

/-- Whether a method is idempotent: "PUT, DELETE, and safe request methods are idempotent" (RFC 9110, 9.2.2). -/
def isIdempotent (method : Bytes) : Bool :=
  Registry.methods.any fun (name, _, idempotent, _) => idempotent && name.toUTF8 == method && name != "*"

/-- What caching a method allows: "This specification defines caching semantics for GET, HEAD, and POST" (RFC 9110, 9.2.3);
responses to the others are not cacheable (RFC 9110, 9.3.4 to 9.3.8). -/
def isCacheableMethod (method : Bytes) : Bool :=
  ["GET", "HEAD", "POST"].any (·.toUTF8 == method)

/-! ## Status codes -/

/-- The classes of status codes: "The first digit of the status code defines the class of response" (RFC 9110, 15). -/
inductive Class where
  /-- "The request was received, continuing process". -/
  | informational
  /-- "The request was successfully received, understood, and accepted". -/
  | successful
  /-- "Further action needs to be taken in order to complete the request". -/
  | redirection
  /-- "The request contains bad syntax or cannot be fulfilled". -/
  | clientError
  /-- "The server failed to fulfill an apparently valid request". -/
  | serverError
deriving DecidableEq, Repr

/-- The class of a status code. "Values outside the range 100..599 are invalid. […] A client that receives a response with an
invalid status code SHOULD process the response as if it had a 5xx (Server Error) status code" (RFC 9110, 15). -/
def Class.of (status : Nat) : Class :=
  if status < 100 then .serverError
  else if status < 200 then .informational
  else if status < 300 then .successful
  else if status < 400 then .redirection
  else if status < 500 then .clientError
  else .serverError

/-- As which status code a client takes one that it does not know: "a client MUST understand the class of any status code, as
indicated by the first digit, and treat an unrecognized status code as being equivalent to the x00 status code of that class"
(RFC 9110, 15). `known` are those that it knows. -/
def understood (known : List Nat) (status : Nat) : Nat :=
  if status < 100 || 599 < status then 500
  else if known.contains status then status
  else status / 100 * 100

/-- The status codes that RFC 9110 defines. -/
def definedCodes : List Nat :=
  Registry.statusCodes.map (·.1)

/-- Whether a response is an interim one: "zero or more "interim" (non-final) responses with status codes in the "informational"
(1xx) range, followed by exactly one "final" response with a status code in one of the other ranges" (RFC 9110, 15). -/
def isInterim (status : Nat) : Bool :=
  Class.of status = .informational

/-- What a client does with an interim response: it goes on (RFC 9110, 15.2). "A user agent MAY ignore unexpected 1xx
responses." -/
inductive Interim where
  /-- "the 100 response indicates that the server wishes to receive the request content […] The client ought to continue sending
  the request and discard the 100 response" (RFC 9110, 15.2.1), when it had asked for that. -/
  | sendContent
  /-- The protocols that the connection goes on with, by the names under which the client knows them: "Although protocol names
  are registered with a preferred case, recipients SHOULD use case-insensitive comparison when matching each protocol-name to
  supported protocols" (RFC 9110, 7.8 and 15.2.2). One that the client did not ask for is as it came. -/
  | switch (protocols : List Bytes)
  /-- Nothing for this connection. `103` can have links that somebody else reads. -/
  | ignore
deriving DecidableEq, Repr

/-- What an interim response means for the connection. `isWaiting` says that the client waits with its content (RFC 9110,
10.1.1), and `known` are the protocols that it asked for. -/
def Interim.of (isWaiting : Bool) (known : List Bytes) (status : Nat) (headers : Fields) : Interim :=
  if status = 100 then if isWaiting then .sendContent else .ignore
  else if status = 101 then .switch ((headers.members "Upgrade").map fun own => (known.find? (sameName own)).getD own)
  else .ignore

/-- The status codes whose responses can be reused with a lifetime that a cache guesses: "Responses with status codes that are
defined as heuristically cacheable (e.g., 200, 203, 204, 206, 300, 301, 308, 404, 405, 410, 414, and 501 in this specification)
can be reused by a cache with heuristic expiration unless otherwise indicated by the method definition or explicit cache
controls [CACHING]; all other status codes are not heuristically cacheable" (RFC 9110, 15.1). The section of each of them says
the same. -/
def heuristicallyCacheable : List Nat :=
  [200, 203, 204, 206, 300, 301, 308, 404, 405, 410, 414, 501]

/-! ## The content of a response -/

/-- Whether a response has content, by the method of its request and its status code (RFC 9110, 6.4.1): "Responses to the HEAD
request method (Section 9.3.2) never include content", "2xx (Successful) responses to a CONNECT request method (Section 9.3.6)
switch the connection to tunnel mode instead of having content", and "[a]ll 1xx (Informational), 204 (No Content), and 304 (Not
Modified) responses do not include content". "All other responses do include content, although that content might be of zero
length." -/
def hasContent (method : Bytes) (status : Nat) : Bool :=
  !(method == "HEAD".toUTF8 || isInterim status || status = 204 || status = 304 || isTunnel)
where
  isTunnel : Bool := method == "CONNECT".toUTF8 && Class.of status = .successful

/-- Whether a response makes the connection a tunnel: "Any 2xx (Successful) response indicates that the sender (and all inbound
proxies) will switch to tunnel mode immediately after the response header section", and "[a]ny response other than a successful
response indicates that the tunnel has not yet been formed" (RFC 9110, 9.3.6). -/
def isTunnel (method : Bytes) (status : Nat) : Bool :=
  method == "CONNECT".toUTF8 && Class.of status = .successful

/-- What the content of a response is a representation of (RFC 9110, 6.4.2). -/
inductive Identified where
  /-- There is no content. -/
  | none
  /-- The target of the request. -/
  | target
  /-- The same, but somebody on the way may have changed it: 203. -/
  | changedTarget
  /-- Parts of the representation: 206. -/
  | parts
  /-- What the sender says that it is, by an address (`Content-Location`). -/
  | claimed (uri : Bytes)
  /-- HTTP does not say. -/
  | unknown
deriving DecidableEq, Repr

/-- What the content of a response is (RFC 9110, 6.4.2), by the first of the six rules that applies. `isTarget` says whether an
address is that of the target, after it was resolved. -/
def Identified.of (method : Bytes) (status : Nat) (headers : Fields) (isTarget : Bytes → Bool) : Identified :=
  let isGet := method == "GET".toUTF8
  if method == "HEAD".toUTF8 || status = 204 || status = 304 then .none
  else if isGet && status = 200 then .target
  else if isGet && status = 203 then .changedTarget
  else if isGet && status = 206 then .parts
  else match headers.value? "Content-Location" with
    | some uri => if isTarget uri then .target else .claimed uri
    | Option.none => .unknown

/-- What the content of a request is (RFC 9110, 6.4.2): with a `Content-Location` "the sender asserts that the content is a
representation of the resource identified by the Content-Location field value", which nobody can trust without another proof,
and "[o]therwise, the content is unidentified by HTTP". -/
def Identified.ofRequest (content : Option Bytes) (headers : Fields) : Identified :=
  if content.isNone then .none else (headers.value? "Content-Location").elim .unknown .claimed

end Net.Http
