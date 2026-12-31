import Net.Gen.Grammar.HttpCaching
import Net.Http.Client
import Net.Http.Structured

/-!
# The cache of HTTP

What a cache stores, when it reuses that, and how it asks whether that is still right (RFC 9111), with the directives of RFC
5861 (stale responses while one asks again, or after an error) and RFC 8246 (`immutable`), and those for one kind of cache (RFC
9213). `Cache.look` says what to do with a request, `Cache.take` what a response does to the cache.

The one of a browser is private and can be `isShared := false`; the rules for shared ones are here too, for they are the same
texts and some of them say what a private one need not do.
-/

namespace Net.Http

open Net.Grammar

/-! ## Directives -/

/-- A directive: a name in lower case, for they are "to be compared case-insensitively", and what it says: directives "have an
optional argument that can use both token and quoted-string syntax" (RFC 9111, 5.2). -/
abbrev Directive := Bytes × Option Bytes

/-- The directives of `Cache-Control`, from all of its lines. Both forms of an argument are read, "even if a specific form is
required for generation" (RFC 9111, 5.2). -/
def directives (headers : Fields) (name : String := "Cache-Control") : List Directive :=
  (headers.members name).map fun own =>
    let (word, rest) := own.toList.span (· != 0x3d)
    (lower (trim ⟨word.toArray⟩), if rest.isEmpty then none else some (unquoted (trim ⟨(rest.drop 1).toArray⟩)))

/-- Whether a directive is there. "A cache MUST ignore unrecognized cache directives" (RFC 9111, 5.2.3): nobody asks for
them. -/
def hasDirective (all : List Directive) (name : String) : Bool :=
  all.any (·.1 == name.toUTF8)

/-- The largest number of seconds: "If a cache receives a delta-seconds value greater than the greatest integer it can
represent, or if any of its subsequent calculations overflows, the cache MUST consider the value to be 2147483648 (2^31) or the
greatest positive integer it can conveniently represent" (RFC 9111, 1.2.2). Nothing overflows here, and this is what a larger
one counts as. -/
def mostSeconds : Nat := 2 ^ 31

/-- `delta-seconds = 1*DIGIT`: "a non-negative integer, representing time in seconds" (RFC 9111, 1.2.2). -/
def seconds? (own : Bytes) : Option Nat :=
  (decimal? own).map (min · mostSeconds)

/-- What the number of a directive says. -/
inductive Seconds where
  | absent
  /-- It is there without a number, or with something else: "Caches are encouraged to consider responses that have invalid
  freshness information (e.g., a max-age directive with non-integer content) to be stale" (RFC 9111, 4.2.1). -/
  | invalid
  | of (n : Nat)
deriving DecidableEq, Repr

/-- The number of a directive. "When there is more than one value present for a given directive […], either the first occurrence
should be used or the response should be considered stale" (RFC 9111, 4.2.1): it is the first one. -/
def secondsOf (all : List Directive) (name : String) : Seconds :=
  match all.find? (·.1 == name.toUTF8) with
  | none => .absent
  | some (_, none) => .invalid
  | some (_, some value) => (seconds? value).elim .invalid .of

/-- The same as an `Option`, for what an invalid one says nothing about. -/
def Seconds.value? : Seconds → Option Nat
  | .of n => some n
  | _ => none

/-- The names of fields that `no-cache` or `private` has: `none` when the directive is not there, `[]` when it has no argument,
and then it is for the whole response (RFC 9111, 5.2.2.4; RFC 9111, 5.2.2.7). "Field names are case-insensitive", and any name
can be there. -/
def namesOf (all : List Directive) (name : String) : Option (List Bytes) :=
  match all.filter (·.1 == name.toUTF8) with
  | [] => none
  | own => if own.any (·.2.isNone) then some []
      else some (own.flatMap fun directive => (members (directive.2.getD .empty)).map lower)

/-- A directive as a sender writes it: numbers as tokens, for "[a] sender MUST NOT generate the quoted-string form" of them (RFC
9111, 5.2.1.1, 5.2.1.2, 5.2.1.3, 5.2.2.1 and 5.2.2.10), and lists of names always between quotation marks: "A sender SHOULD NOT
generate the token form (even if quoting appears not to be needed for single-entry lists)" (RFC 9111, 5.2.2.4; RFC 9111,
5.2.2.7). -/
def writeDirective (name : String) (argument : Option Bytes := none) (isList : Bool := false) : Bytes :=
  name.toUTF8 ++ argument.elim .empty fun value => "=".toUTF8 ++ if isList then quoted value else written value

/-! ## Directives for one kind of cache -/

/-- The directives that a cache goes by (RFC 9213, 2.2): "When a cache that implements this specification receives a response
with one or more of the header field names on its target list, the cache MUST select the first (in target-list order) field
with a valid, non-empty value and use its value to determine the caching policy for the response, and it MUST ignore the
Cache-Control and Expires header fields in that response, unless no valid, non-empty value is available from the listed header
fields." `targets` is that list, empty for a cache of a browser. A targeted field is a dictionary (RFC 9213, 2.1), whose members
that are not true or a number are left out. The result says whether it is a targeted one. -/
def policyOf (targets : List String) (headers : Fields) : List Directive × Bool :=
  let targeted (name : String) : Option (List Directive) :=
    match Structured.readLines .dictionary (headers.values name) with
    | some (.dictionary members) =>
      if members.isEmpty then none
      else some (members.filterMap fun (key, member) => match member with
        | .item { bare := .boolean true, .. } => some (lower key.toUTF8, none)
        | .item { bare := .integer n, .. } => some (lower key.toUTF8, some (toString n).toUTF8)
        | .item { bare := .token value, .. } | .item { bare := .string value, .. } => some (lower key.toUTF8, some value.toUTF8)
        | _ => none)
    | _ => none
  match targets.findSome? targeted with
  | some own => (own, true)
  | none => (directives headers, false)

/-! ## Stored responses -/

/-- What a cache does where RFC 9111 lets it choose. -/
structure CacheRules where
  /-- "A "shared cache" is a cache that stores responses for reuse by more than one user", and "[a] "private cache", in
  contrast, is dedicated to a single user; often, they are deployed as a component of a user agent" (RFC 9111, 1). -/
  isShared : Bool := false
  targets : List String := []
  /-- The fraction of the time since the last change for which a response without a date is good: "A typical setting of this
  fraction might be 10%" (RFC 9111, 4.2.2). -/
  fraction : Nat × Nat := (1, 10)
  /-- The most that a cache guesses. -/
  mostGuessed : Nat := 7 * 86400
  /-- Whether `immutable` is heard: "Clients SHOULD ignore the immutable extension from resources that are not part of an
  authenticated context such as HTTPS" (RFC 8246, 3). -/
  hearsImmutable : Bool := true
  /-- Whether a stale response may be used while one asks again, and after an error (RFC 5861, 3 and 4). -/
  servesStale : Bool := true
  /-- Whether the clock can be believed: "A cache without a clock (Section 5.6.7 of [HTTP]) MUST revalidate stored responses
  upon every use" (RFC 9111, 4). -/
  hasClock : Bool := true
  /-- Whether parts are stored and put together (RFC 9111, 3.3 and 3.4). -/
  storesParts : Bool := true
deriving DecidableEq, Repr

/-- A stored response, with what of its request says when it can be used again: "The "cache key" is the information a cache uses
to choose a response and is composed from, at a minimum, the request method and target URI used to retrieve the stored response"
(RFC 9111, 2). `partition` is what else a cache puts into the key (RFC 9111, 2), for a browser the site that asked (RFC 9111,
7). -/
structure Stored where
  method : Bytes
  uri : Uri
  partition : Bytes := .empty
  /-- The fields of the request, for `Vary`. -/
  request : Fields
  status : Nat
  /-- "Caches MUST include all received response header fields -- including unrecognized ones -- when storing a response" (RFC
  9111, 3.1), but for some. -/
  headers : Fields
  /-- "Caches MAY either store trailer fields separate from header fields or discard them. Caches MUST NOT combine trailer
  fields with header fields" (RFC 9111, 3.1). -/
  trailers : Fields := []
  content : Bytes
  /-- What is there of the content, when it is not whole: "provided that the stored response is recorded as being incomplete"
  (RFC 9111, 3.3). -/
  parts : Option Partial := none
  requestTime : Time
  responseTime : Time
  /-- It has to be asked about before it is used again. -/
  isInvalid : Bool := false
  /-- The response had a length of its own, or chunks (RFC 8246, 3). -/
  isWholeForSure : Bool := true
deriving DecidableEq, Repr

/-- The status codes whose rules for caching this cache knows (RFC 9111, 3): "a cache has "understood" a request method or a
response status code if it recognizes it and implements all specified caching-related behavior." 206 and 304 are understood by a
cache with parts. -/
def understoodCodes (rules : CacheRules) : List Nat :=
  definedCodes.filter fun code => 200 ≤ code && code != 306 && (rules.storesParts || code != 206)

/-- The time when a response was made: its `Date`, or when it came (RFC 9111, 4.2.1; RFC 9110, 6.6.1). -/
def dateValue (headers : Fields) (received : Time) : Time :=
  ((headers.value? "Date").bind fun value => readDate received value true).getD received

/-- `Expires`: "A cache recipient MUST interpret invalid date formats, especially the value "0", as representing a time in the
past (i.e., "already expired")" (RFC 9111, 5.3). The names in a date can be in any case, and a zone that is not GMT makes it
invalid (RFC 9111, 4.2). `none` when the field is not there; of several the first one counts. -/
def expires? (headers : Fields) (received : Time) : Option (Option Time) :=
  match headers.values "Expires" with
  | [] => none
  | first :: _ => some (readDate received first true)

/-- How long a response is good from the time when it was made (RFC 9111, 4.2.1). -/
inductive Lifetime where
  | explicit (n : Nat)
  | heuristic (n : Nat)
  | none
deriving DecidableEq, Repr

/-- The seconds of a lifetime; without one there are none. -/
def Lifetime.seconds : Lifetime → Nat
  | .explicit n | .heuristic n => n
  | .none => 0

/-- "A cache can calculate the freshness lifetime (denoted as freshness_lifetime) of a response by evaluating the following
rules and using the first match" (RFC 9111, 4.2.1):

* "If the cache is shared and the s-maxage response directive (Section 5.2.2.10) is present, use its value, or
* If the max-age response directive (Section 5.2.2.1) is present, use its value, or
* If the Expires response header field (Section 5.3) is present, use its value minus the value of the Date response header field
  […], or
* Otherwise, no explicit expiration time is present in the response. A heuristic freshness lifetime might be applicable".

"A cache MUST NOT use heuristics to determine freshness when an explicit expiration time is present", and only for a status code
that allows them, or with `public` or `private` (RFC 9111, 4.2.2; RFC 9111, 5.2.2.9). They need a `Last-Modified`: "a heuristic
expiration value that is no more than some fraction of the interval since that time". "If a response includes a Cache-Control
header field with the max-age directive (Section 5.2.2.1), a recipient MUST ignore the Expires header field" (RFC 9111, 5.3),
also when it is no number. -/
def lifetimeOf (rules : CacheRules) (status : Nat) (headers : Fields) (received : Time) : Lifetime :=
  let (all, isTargeted) := policyOf rules.targets headers
  let shared := if rules.isShared then secondsOf all "s-maxage" else .absent
  match shared, secondsOf all "max-age" with
  | .of n, _ => .explicit n
  | .invalid, _ | .absent, .invalid => .explicit 0
  | .absent, .of n => .explicit n
  | .absent, .absent =>
    let date := dateValue headers received
    match if isTargeted then Option.none else expires? headers received with
    | some own => .explicit (own.elim 0 fun own => (own - date).toNat)
    | Option.none =>
      let isAllowed := heuristicallyCacheable.contains status || hasDirective all "public" || !rules.isShared &&
        hasDirective all "private"
      match if isAllowed then (headers.value? "Last-Modified").bind fun value => readDate received value true
        else Option.none with
      | some modified => .heuristic (min rules.mostGuessed ((date - modified).toNat * rules.fraction.1 / rules.fraction.2))
      | Option.none => .none

/-- `Age` as a number: "a cache encountering a message with a list-based Age field value SHOULD use the first member of the
field value, discarding subsequent ones. If the field value […] is invalid (e.g., it contains something other than a
non-negative integer), a cache SHOULD ignore the field" (RFC 9111, 5.1). It is 0 then (RFC 9111, 4.2.3). -/
def ageValue (headers : Fields) : Nat :=
  (((headers.members "Age").head?).bind seconds?).getD 0

/-- How old a response is now (RFC 9111, 4.2.3):

```
apparent_age = max(0, response_time - date_value);
response_delay = response_time - request_time;
corrected_age_value = age_value + response_delay;
corrected_initial_age = max(apparent_age, corrected_age_value);
resident_time = now - response_time;
current_age = corrected_initial_age + resident_time;
```

These are times of our own clock but for `date_value`. No time zone plays a part (RFC 9111, 4.2). -/
def Stored.age (own : Stored) (now : Time) : Nat :=
  let apparentAge := (own.responseTime - dateValue own.headers own.responseTime).toNat
  let responseDelay := (own.responseTime - own.requestTime).toNat
  let correctedAgeValue := ageValue own.headers + responseDelay
  let correctedInitialAge := max apparentAge correctedAgeValue
  let residentTime := (now - own.responseTime).toNat
  min mostSeconds (correctedInitialAge + residentTime)

/-- How long a stored response is good. -/
def Stored.lifetime (own : Stored) (rules : CacheRules) : Lifetime :=
  lifetimeOf rules own.status own.headers own.responseTime

/-- `response_is_fresh = (freshness_lifetime > current_age)`: "A "fresh" response is one whose age has not yet exceeded its
freshness lifetime. Conversely, a "stale" response is one where it has" (RFC 9111, 4.2). -/
def Stored.isFresh (own : Stored) (rules : CacheRules) (now : Time) : Bool :=
  own.age now < (own.lifetime rules).seconds

/-- For how long a response is stale already. -/
def Stored.staleness (own : Stored) (rules : CacheRules) (now : Time) : Nat :=
  own.age now - (own.lifetime rules).seconds

/-! ## What is stored -/

/-- What a cache was asked for. -/
structure CacheRequest where
  method : Bytes
  uri : Uri
  partition : Bytes := .empty
  headers : Fields
deriving DecidableEq, Repr

/-- The fields of a response that are not stored (RFC 9111, 3.1): those of the connection and those that `Connection` lists,
those of the proxy, and those that `no-cache` or, in a shared cache, `private` names, for these two "can have arguments that
prevent storage of header fields by all caches and shared caches, respectively". -/
def isExcepted (rules : CacheRules) (headers : Fields) (own : Field) : Bool :=
  let (all, _) := policyOf rules.targets headers
  let named := (namesOf all "no-cache").getD [] ++ if rules.isShared then (namesOf all "private").getD [] else []
  connectionFields.any (sameName own.name ·.toUTF8) || (connectionOptions headers).contains (lower own.name) ||
    named.contains (lower own.name) ||
    ["Proxy-Authenticate", "Proxy-Authentication-Info", "Proxy-Authorization", "Trailer"].any (sameName own.name ·.toUTF8)

/-- Whether a cache may store a response to a request: "A cache MUST NOT store a response to a request unless" all of these are
so (RFC 9111, 3):

* "the request method is understood by the cache", here `GET`, `HEAD` and `POST`, the last one only with a lifetime and a
  `Content-Location` that is the target (RFC 9110, 9.3.3);
* "the response status code is final", and "if the response status code is 206 or 304, or the must-understand cache directive
  […] is present: the cache understands the response status code";
* "the no-store cache directive is not present in the response", or it is there with `must-understand`: "the cache SHOULD ignore
  the no-store directive if it understands and implements the status code's caching requirements" (RFC 9111, 5.2.2.3); and not
  in the request: a "cache MUST NOT store any part of either this request or any response to it" (RFC 9111, 5.2.1.5);
* if the cache is shared, `private` is not there or has names, and `Authorization` is not in the request or `must-revalidate`,
  `public` or `s-maxage` is in the response (RFC 9111, 3; RFC 9111, 3.5);
* and the response has something that says that it can be: `public`, for a private cache `private`, `Expires`, `max-age`, for a
  shared one `s-maxage`, or a status code that is cacheable by itself.

A response that is not whole is stored only from `GET` with 200, or with 206 (RFC 9111, 3.3), and of 206 and 304 no others. -/
def canStore (rules : CacheRules) (request : CacheRequest) (response : Response) : Bool :=
  let (all, isTargeted) := policyOf rules.targets response.headers
  let status := response.status
  let isUnderstood := (understoodCodes rules).contains status
  let has := hasDirective all
  let isPost := request.method == "POST".toUTF8
  let isExplicit := has "max-age" || rules.isShared && has "s-maxage" || !isTargeted && response.headers.has "Expires"
  let isGet := request.method == "GET".toUTF8
  isCacheableMethod request.method && (!isPost || isExplicit && isAtTarget request.uri status response.headers) &&
  200 ≤ status && status != 304 && (!(status = 206 || has "must-understand") || isUnderstood) &&
  !hasDirective (directives request.headers) "no-store" && (!has "no-store" || has "must-understand" && isUnderstood) &&
  (!rules.isShared || namesOf all "private" != some []) &&
  (!rules.isShared || !request.headers.has "Authorization" || has "must-revalidate" || has "public" || has "s-maxage") &&
  (has "public" || !rules.isShared && has "private" || isExplicit || heuristicallyCacheable.contains status) &&
  (response.isComplete && status != 206 || isGet && rules.storesParts &&
    (status = 200 || status = 206 && ((response.headers.value? "Content-Range").bind ContentRange.parse).isSome))

/-- The part of a representation that a 206 has, or what is there of a 200 that broke: "a 206 (Partial Content) response MAY be
stored as if it were an incomplete 200 (OK) response" (RFC 9111, 3.3). -/
def partsOf (response : Response) : Option Partial :=
  if response.status = 206 then
    match (response.headers.value? "Content-Range").bind ContentRange.parse with
    | some (.part first last length) => if last + 1 - first = response.content.size then
        some { length, pieces := [(first, response.content)] } else none
    | _ => none
  else if response.isComplete then none
  else some { length := (contentLength false response.headers).bind id, pieces := if response.content.size = 0 then []
              else [(0, response.content)] }

/-- A response as it is stored. A date of its own it gets when it has none: a recipient with a clock "MUST record the time it
was received and append a corresponding Date header field to the message's header section if it is cached" (RFC 9110, 6.6.1). -/
def Stored.of (rules : CacheRules) (request : CacheRequest) (response : Response) (requestTime responseTime : Time) : Stored :=
  let parts := partsOf response
  { method := request.method, uri := { request.uri with fragment := none }, partition := request.partition, request :=
    request.headers, requestTime, responseTime,
    status := if parts.isSome then 200 else response.status, parts, content := response.content, trailers := response.trailers,
    headers := withDate responseTime (response.headers.filter fun own => !isExcepted rules response.headers own &&
      !(response.status = 206 && sameName own.name "Content-Range".toUTF8)),
    isWholeForSure := response.isComplete &&
      (response.headers.has "Content-Length" || response.headers.has "Transfer-Encoding" || 2 ≤ response.version.major) }

/-- The fields of a stored response with newer ones: "the cache MUST add each header field in the provided response to the
stored response, replacing field values that are already present, with the following exceptions" (RFC 9111, 3.2): those that are
not stored, `Content-Length`, those that the client has worked off, as `Content-Range`, and those that what is stored depends
on, as `Content-Encoding` when the content is stored decoded, `depends`. -/
def updatedFields (rules : CacheRules) (stored new : Fields) (depends : List String := []) : Fields :=
  let kept := Fields.without (new.filter fun own => !isExcepted rules new own) (["Content-Length", "Content-Range"] ++ depends)
  let names := (kept.map fun own => lower own.name).eraseDups
  stored.filter (fun own => !names.contains (lower own.name)) ++ kept

/-! ## Which stored response is for a request -/

/-- The value of a field for the comparison of two requests: with all lines as one and without white space around the members
(RFC 9111, 4.1): "adding or removing whitespace, where allowed in the header field's syntax", and "combining multiple header
field lines with the same field name". Of the fields with weights the order of the members and the case of their names say
nothing: they are sorted. -/
def normalized (headers : Fields) (name : Bytes) : Option (List Bytes) :=
  let lines := headers.filter fun own => sameName own.name name
  if lines.isEmpty then none
  else
    let all := lines.flatMap fun own => members own.value
    let isOfNames := ["accept", "accept-encoding", "accept-language", "accept-charset"].any (·.toUTF8 == lower name)
    if isOfNames then some (sorted (all.map fun own => ⟨((lower own).toList.filter fun b => !isBlank b).toArray⟩)) else some all
where
  sorted (all : List Bytes) : List Bytes :=
    all.foldl (fun done own => let (before, behind) := done.span fun other => other.toList < own.toList; before ++
      own :: behind) []

/-- Whether the fields that a stored response depends on are the same in another request (RFC 9111, 4.1): "the cache MUST NOT
use that stored response without revalidation unless all the presented request header fields nominated by that Vary field value
match those fields in the original request". "If (after any normalization that might take place) a header field is absent from a
request, it can only match another request if it is also absent there. A stored response with a Vary header field value
containing a member "*" always fails to match." -/
def Stored.varies (own : Stored) (request : Fields) : Bool :=
  match Vary.of own.headers with
  | .everything => true
  | .fields names => !names.all fun name => normalized own.request name == normalized request name

/-- Whether a method can be answered with what another one got: `GET` and `HEAD` with a response to `GET`, `HEAD` with one to
`HEAD`, and both with one to `POST` that is the representation of the target; never `POST`: "a POST request cannot be satisfied
by a cached POST response because POST is potentially unsafe" (RFC 9110, 9.3.3; RFC 9110, 9.3.1; RFC 9110, 9.3.2). -/
def canAnswer (stored asked : Bytes) : Bool :=
  let is (own : Bytes) (name : String) := own == name.toUTF8
  is asked "GET" && (is stored "GET" || is stored "POST") || is asked "HEAD" && isCacheableMethod stored

/-- The responses that a request could get, the most recent ones first: with the same target and partition, and a method that
allows it (RFC 9111, 4). -/
def candidates (all : List Stored) (request : CacheRequest) : List Stored :=
  let own := all.filter fun stored => stored.partition == request.partition &&
    stored.uri.normal == ({ request.uri with fragment := none } : Uri).normal && canAnswer stored.method request.method
  own.foldl (fun done stored =>
    let time (own : Stored) := dateValue own.headers own.responseTime
    let (before, behind) := done.span fun other => time stored < time other
    before ++ stored :: behind) []

/-- The response for a request: "When more than one suitable response is stored, a cache MUST use the most recent one (as
determined by the Date header field)" (RFC 9111, 4). Those without `Vary` go after those with one that matches: "When a cache
has multiple stored responses for a target URI and one or more omits the Vary header field, the cache SHOULD choose the most
recent […] stored response with a valid Vary field value" (RFC 9111, 4.1). -/
def chosenFor (all : List Stored) (request : CacheRequest) : Option Stored :=
  let matching := (candidates all request).filter fun own => !own.varies request.headers
  (matching.find? (·.headers.has "Vary")).or matching.head?

/-! ## Reuse -/

/-- What of a content is asked for, when the cache has it: a whole response, or a part of it as 206. -/
def answer (stored : Stored) (request : CacheRequest) (now : Time) : Option Response := do
  let version : Version := { major := 1, minor := 1 }
  -- "the cache MUST generate an Age header field (Section 5.1), replacing any present in the response with a value equal to the
  -- stored response's current_age" (RFC 9111, 4).
  let headers := stored.headers.set (field "Age" (toString (stored.age now)))
  let validators := Validators.of now stored.headers stored.trailers
  let whole : Option Response := match stored.parts with
    | none => some { status := stored.status, version, headers, trailers := stored.trailers, content :=
                     if request.method == "HEAD".toUTF8 then .empty else stored.content }
    | some parts => parts.whole?.map fun content =>
        { status := 200, version, headers := headers.set (field "Content-Length" (toString content.size)), content }
  -- "If a request contains an If-Modified-Since header field and the Last-Modified header field is not present in a stored
  -- response, a cache SHOULD use the stored response's Date field value (or, if no Date field is present, the time that the
  -- stored response was received) to evaluate the conditional" (RFC 9111, 4.3.2).
  let validators := if validators.modified.isNone then
    { validators with modified := some (dateValue stored.headers stored.responseTime), date := none } else validators
  let ranges := ((request.headers.value? "Range").bind Ranges.parse).filter fun _ => request.method == "GET".toUTF8
  -- "the cache SHOULD evaluate any applicable conditional header field preconditions received in that request with respect to
  -- the corresponding validators contained within the stored response" (RFC 9111, 4.3.2), for a 200 or a 206.
  match if stored.status = 200 then evaluate now request.method request.headers validators else .go with
  | .notModified =>
    -- "the server generating a 304 response MUST generate any of the following header fields that would have been sent in a 200
    -- (OK) response to the same request" (RFC 9110, 15.4.5).
    some { status := 304, version, headers := headers.filter fun own =>
           ["Content-Location", "Date", "ETag", "Vary", "Cache-Control", "Expires", "Age"].any (sameName own.name ·.toUTF8) }
  | .withoutRange => whole
  | .go =>
    match ranges with
    | some { parts := [range], .. } =>
      let parts := stored.parts.getD { length := some stored.content.size, pieces := [(0, stored.content)] }
      match parts.length.bind fun length => (range.bytes? length).map fun found => (length, found) with
      | some (length, first, behind) =>
        -- "the request is partial and specifies a range wholly within the incomplete response", and it is answered with 206
        -- (RFC 9111, 3.3).
        match parts.pieces.find? fun (start, piece) => start ≤ first && behind ≤ start + piece.size with
        | some (start, piece) =>
          let range := (ContentRange.part first (behind - 1) (some length)).write
          some { status := 206, version, content := piece.extract (first - start) (behind - start),
                 headers := (headers.set { name := "Content-Range".toUTF8, value :=
                                           range }).set (field "Content-Length" (toString (behind - first))) }
        | none => none
      | none => whole
    | _ => whole

/-- What a cache does with a request. -/
inductive Lookup where
  /-- It answers it. -/
  | use (response : Response)
  /-- It answers it, and asks the server at the same time whether that is still right (RFC 5861, 3). -/
  | useAndRevalidate (response : Response) (request : Fields)
  /-- It asks the server with these conditions whether what it has is right. -/
  | revalidate (request : Fields)
  /-- It asks the server for what is missing (RFC 9111, 3.3). -/
  | complete (request : Fields)
  /-- It asks the server. -/
  | forward
  /-- It answers with 504 (RFC 9111, 5.2.1.7; RFC 9111, 5.2.2.2). -/
  | unavailable
deriving DecidableEq, Repr

/-- Whether a response has to be asked about although it is fresh: with `no-cache` and no names (RFC 9111, 5.2.2.4), when it was
made invalid (RFC 9111, 4.4), and always without a clock (RFC 9111, 4). With names the listed fields are left out of what is
stored (`isExcepted`), so that the rest can be used. -/
def Stored.needsValidation (own : Stored) (rules : CacheRules) : Bool :=
  own.isInvalid || !rules.hasClock || namesOf (policyOf rules.targets own.headers).1 "no-cache" == some []

/-- Whether a stale response may never be used: "A cache MUST NOT generate a stale response if it is prohibited by an explicit
in-protocol directive (e.g., by a no-cache response directive, a must-revalidate response directive, or an applicable s-maxage
or proxy-revalidate response directive […])" (RFC 9111, 4.2.4; RFC 9111, 5.2.2.2). -/
def Stored.forbidsStale (own : Stored) (rules : CacheRules) : Bool :=
  let has := hasDirective (policyOf rules.targets own.headers).1
  own.needsValidation rules || has "must-revalidate" || rules.isShared && (has "proxy-revalidate" || has "s-maxage")

/-- The conditions with which a stored response is asked about (RFC 9111, 4.3.1): "MUST send the relevant entity tags (using
If-Match, If-None-Match, or If-Range) if the entity tags were provided in the stored response(s) being validated", those of all
responses that the target has, and "SHOULD send the Last-Modified value (using If-Modified-Since) if the request is not for a
subrange, a single stored response is being validated, and that response contains a Last-Modified value". A request that has
conditions of its own keeps them. -/
def conditions (all : List Stored) (request : CacheRequest) : Fields :=
  let own := (candidates all request).filter fun stored => stored.parts.isNone
  let isPart := request.headers.has "Range"
  if request.headers.has "If-None-Match" || request.headers.has "If-Modified-Since" then [] else
  (revalidation (own.map (·.headers))).filter fun field => !(isPart && sameName field.name "If-Modified-Since".toUTF8)

/-- What to do with a request (RFC 9111, 4): "a cache MUST NOT reuse a stored response unless" its target, its method and the
fields of `Vary` match (`chosenFor`), it "does not contain the no-cache directive (Section 5.2.2.4), unless it is successfully
validated", and it is "fresh", "allowed to be served stale", or "successfully validated". "A cache MUST write through requests
with methods that are unsafe". The request can want more (RFC 9111, 5.2.1): `no-cache`, `max-age` for how old it may be,
`min-fresh` for how long it still has to be good, `max-stale` for how stale it may be, and `only-if-cached`. `isDisconnected`
says that the server cannot be reached: a stale response may be used then when nothing forbids it, and else the answer is 504
(RFC 9111, 4.2.4; RFC 9111, 5.2.2.2). `isReload` says that the user wants it new. -/
def look (rules : CacheRules) (all : List Stored) (request : CacheRequest) (now : Time) (isDisconnected isReload : Bool :=
  false) : Lookup :=
  let asked := directives request.headers
  let onlyCached := hasDirective asked "only-if-cached"
  let ask (stored : Option Stored) : Lookup :=
    if onlyCached then .unavailable
    else
      let conditions := conditions all request
      if conditions.isEmpty || stored.isNone && conditions.isEmpty then .forward else .revalidate conditions
  if !(request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8) then .forward
  else match chosenFor all request with
    | none => ask none
    | some stored =>
      match answer stored request now with
      | none =>
        -- What is stored is not whole, and the request asks for more than that.
        if onlyCached then .unavailable
        -- "A server MUST ignore a Range header field received with a request method that is unrecognized or for which range
        -- handling is not defined. For this specification, GET is the only method for which range handling is defined" (RFC
        -- 9110, 14.2).
        else if request.method != "GET".toUTF8 then .forward
        else match stored.parts with
          | some parts =>
            match parts.prefix?, ifRange? (Validators.of now stored.headers) (stored.headers.value? "Last-Modified"),
              request.headers.has "Range" with
            | some content, some condition, false =>
                .complete [{ name := "Range".toUTF8, value := (Ranges.write { parts := [.from content.size none] }) },
                condition]
            | _, _, _ => .forward
          | none => .forward
      | some response =>
        let age := stored.age now
        let lifetime := (stored.lifetime rules).seconds
        let staleness := age - lifetime
        let own := (policyOf rules.targets stored.headers).1
        -- "Clients SHOULD NOT issue a conditional request during the response's freshness lifetime (e.g., upon a reload) unless
        -- explicitly overridden by the user" (RFC 8246, 2).
        let isImmutable := rules.hearsImmutable && hasDirective own "immutable" && stored.isWholeForSure &&
          stored.uri.scheme == some "https".toUTF8
        let mustAsk := stored.needsValidation rules || hasDirective asked "no-cache" || isReload && !isImmutable
        let isYoung := match secondsOf asked "max-age" with
          | .of n => age ≤ n
          | .invalid => false
          | .absent => true
        -- "a response whose freshness lifetime is no less than its current age plus the specified time" (RFC 9111, 5.2.1.3)
        let isLong := (secondsOf asked "min-fresh").value?.all fun n => age + n ≤ lifetime
        if !mustAsk && isYoung && isLong && age < lifetime then .use response
        else if stored.forbidsStale rules || mustAsk then if isDisconnected then .unavailable else ask (some stored)
        else
          let isTaken := match secondsOf asked "max-stale" with
            | .of n => staleness ≤ n
            | .invalid => (asked.find? (·.1 == "max-stale".toUTF8)).any (·.2.isNone)
            | .absent => false
          let isAllowed := isYoung && isLong && isTaken
          if isAllowed then .use response
          else if isDisconnected then if hasDirective asked "max-age" && !isYoung || !isLong then .unavailable
            else .use response
          else
            match secondsOf own "stale-while-revalidate", (secondsOf asked "max-age") with
            | .of n, .absent => if rules.servesStale && isLong && staleness ≤ n && !onlyCached then
                .useAndRevalidate response (conditions all request) else ask (some stored)
            | _, _ => ask (some stored)

/-- Whether a stale response stands in for an error: "The stale-if-error Cache-Control extension indicates that when an error is
encountered, a cached stale response MAY be used to satisfy the request, regardless of other freshness information" (RFC 5861,
4), in the response or in the request, whose number is "the upper limit to staleness". "In this context, an error is any
situation that would result in a 500, 502, 503, or 504 HTTP response status code being returned"; `none` is one without a
response. A response that must not be used stale is not (RFC 9111, 4.2.4). -/
def staleIfError (rules : CacheRules) (all : List Stored) (request : CacheRequest) (now : Time) (status : Option Nat) :
  Option Response := do
  let stored ← chosenFor all request
  guard (rules.servesStale && status.all [500, 502, 503, 504].contains && !stored.forbidsStale rules)
  let limit (all : List Directive) := (secondsOf all "stale-if-error").value?
  let limits := (limit (directives request.headers)).toList ++ (limit (policyOf rules.targets stored.headers).1).toList
  guard (limits.any (stored.staleness rules now ≤ ·))
  answer stored request now

/-- What a cache says when it may not ask: 504 (RFC 9111, 5.2.1.7; RFC 9111, 5.2.2.2). -/
def unavailable : Response :=
  { status := 504, reason := "Gateway Timeout".toUTF8, version := { major := 1, minor := 1 }, headers := [] }

/-! ## What a response does to a cache -/

/-- The stored responses that a 304 is for (RFC 9111, 4.3.4): of those that the request could have got, with "one or more
"strong validators"" all that have the same one, and none if none has; with a weak one "the most recent of those matching stored
responses"; and without any the only one, when it has none either. -/
def updatedBy (all : List Stored) (request : CacheRequest) (new : Validators) : List Stored :=
  let set := (candidates all request).filter fun own => !own.varies request.headers
  let validators (own : Stored) := Validators.of own.responseTime own.headers own.trailers
  if new.hasStrong then set.filter fun own => new.sharesStrong (validators own)
  else if new.tag.isSome || new.modified.isSome then
    (set.find? fun own => match new.tag, (validators own).tag with
      | some a, some b => a.isWeakMatch b
      | none, _ => new.modified == (validators own).modified
      | _, _ => false).toList
  else match set with
    | [own] => if (validators own).tag.isNone && (validators own).modified.isNone then [own] else []
    | _ => []

/-- A stored response that was found to be right: "the cache MUST update its header fields with the header fields provided in
the 304 (Not Modified) response, as per Section 3.2" (RFC 9111, 4.3.4). Its age counts from then on, "since the stored response
was last validated by the origin server" (RFC 9111, 4.2.3). -/
def Stored.validated (own : Stored) (rules : CacheRules) (headers : Fields) (requestTime responseTime : Time) : Stored :=
  { own with headers := updatedFields rules (own.headers.without ["Age"]) (withDate responseTime headers), requestTime,
             responseTime, isInvalid := false }

/-- The addresses that an unsafe request makes wrong (RFC 9111, 4.4): "A cache MUST invalidate the target URI […] when it
receives a non-error status code in response to an unsafe request method (including methods whose safety is unknown)", 2xx or
3xx, and may those of `Location` and `Content-Location`, but not "if the origin […] of the URI to be invalidated differs from
that of the target URI". -/
def invalidated (request : CacheRequest) (status : Nat) (headers : Fields) : List Uri :=
  if isSafe request.method || !(200 ≤ status && status < 400) then []
  else
    let others := ["Location", "Content-Location"].filterMap fun name => (headers.value? name).map fun own =>
      targetOf request.uri (Uri.parse own)
    { request.uri with fragment := none } :: others.filter fun own => own.origin? == request.uri.origin?

/-- With these addresses gone (RFC 9111, 4.4): "either remove all stored responses whose target URI matches the given URI or
mark them as "invalid" and in need of a mandatory validation". They are marked, in all partitions. -/
def invalidate (all : List Stored) (uris : List Uri) : List Stored :=
  all.map fun own => if uris.any own.uri.isSame then { own with isInvalid := true } else own

/-- What a `HEAD` says of stored responses to `GET` (RFC 9111, 4.3.5): "if the stored response and HEAD response have matching
values for any received validator fields (ETag and Last-Modified) and, if the HEAD response has a Content-Length header field,
the value of Content-Length matches that of the stored response, the cache SHOULD update the stored response […]; otherwise, the
cache SHOULD consider the stored response to be stale." When nothing of the response may be stored (`forbidsMerging`), `updates` is
false: a stored response that agrees with it stays as it was, and one that does not is stale all the same. -/
def takeHead (rules : CacheRules) (all : List Stored) (request : CacheRequest) (headers : Fields) (requestTime responseTime :
  Time) (updates : Bool := true) : List Stored :=
  let could := (candidates all { request with method := "GET".toUTF8 }).filter fun own => !own.varies request.headers
  all.map fun own =>
    if !could.contains own then own
    else
      let isSame (name : String) := (headers.value? name).all fun value => own.headers.value? name == some value
      let length := (contentLength false headers).bind id
      if isSame "ETag" && isSame "Last-Modified" && length.all (· = own.content.size) then
        if updates then own.validated rules headers requestTime responseTime else own
      else { own with isInvalid := true }

/-- A part more for a stored response, when both have the same strong validator (RFC 9111, 3.4; RFC 9110, 15.3.7.3): "a cache
MUST update the stored response header fields using the header fields provided in the new response, as per Section 3.2". -/
def Stored.withPart (own : Stored) (rules : CacheRules) (response : Response) (requestTime responseTime : Time) :
  Option Stored := do
  let new ← partsOf response
  let before := own.parts.getD { length := some own.content.size, pieces := [(0, own.content)] }
  guard (canCombine (Validators.of responseTime response.headers) (Validators.of responseTime own.headers))
  let parts := new.pieces.foldl (fun all (first, bytes) => all.add first bytes) { before with length :=
                                                                                              before.length.or new.length }
  let own := { own with headers := updatedFields rules (own.headers.without ["Age"]) (withDate responseTime response.headers),
                        requestTime, responseTime }
  return match parts.whole? with
    | some content => { own with parts := none, content, headers :=
                                 own.headers.set (field "Content-Length" (toString content.size)) }
    | none => { own with parts := some parts }

/-- Whether a response has a `no-store` that this cache has to obey: in the directives it goes by (`policyOf`), and without a
`must-understand` for a status code that it understands, for then "the cache SHOULD ignore the no-store directive" (RFC 9111,
5.2.2.3). -/
def forbidsStoring (rules : CacheRules) (response : Response) : Bool :=
  let has := hasDirective (policyOf rules.targets response.headers).1
  has "no-store" && !(has "must-understand" && (understoodCodes rules).contains response.status)

/-- Whether a request forbids storing any part of the exchange (RFC 9111, 5.2.1.5). -/
def forbidsStoringRequest (request : CacheRequest) : Bool :=
  hasDirective (directives request.headers) "no-store"

/-- Whether `no-store` on the request or the response forbids merging a 206, updating from `HEAD`, or applying a 304 (RFC 9111,
5.2.1.5 and 5.2.2.5). -/
def forbidsMerging (rules : CacheRules) (request : CacheRequest) (response : Response) : Bool :=
  forbidsStoringRequest request || forbidsStoring rules response

/-- What becomes of a cache with a response of the server, and what the request gets: the response itself, or what was stored
when that is still right (RFC 9111, 4.3.3): "A 304 (Not Modified) response status code indicates that the stored response can be
updated and reused", "[a] full response (i.e., one containing content) indicates that none of the stored responses nominated in
the conditional request are suitable. Instead, the cache MUST use the full response to satisfy the request", and it may be
stored in their place. `hasOwn` says that the request had conditions of its own, whose 304 is for whoever asked. -/
def take (rules : CacheRules) (all : List Stored) (request : CacheRequest) (response : Response) (requestTime responseTime :
  Time) (hasOwn : Bool := false) : List Stored × Response :=
  let all := invalidate all (invalidated request response.status response.headers)
  let isRead := request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8
  if response.status = 304 && isRead then
    let found := updatedBy all request (Validators.of responseTime response.headers response.trailers)
    let updated := all.map fun own => if found.contains own then own.validated rules response.headers requestTime responseTime
      else own
    let shown := if hasOwn then response
      else ((chosenFor updated request).bind fun own => answer own request responseTime).getD response
    -- "The no-store response directive indicates that a cache MUST NOT store any part of either the immediate request or the
    -- response and MUST NOT use the response to satisfy any other request" (RFC 9111, 5.2.2.5): what a 304 with it was for goes
    -- to this request and is stored no longer.
    if forbidsStoring rules response then
      (all.filter fun own => !found.contains own, shown)
    else if forbidsStoringRequest request then
      (all, shown)
    else (updated, shown)
  else
    let isStored := !forbidsMerging rules request response
    let all := if request.method == "HEAD".toUTF8 && response.status = 200 then
      takeHead rules all request response.headers requestTime responseTime isStored else all
    let isSameKey (own : Stored) := own.partition == request.partition && own.uri.isSame request.uri &&
      own.method == request.method && !own.varies request.headers
    let grown := if response.status = 206 && isRead then
      (all.find? isSameKey).bind fun own => (own.withPart rules response requestTime responseTime).map (own, ·) else none
    match grown with
    | some (before, after) =>
      -- Whoever asked gets the parts together also when this one may not be stored: "A cache MUST NOT use an incomplete response to
      -- answer requests unless the response has been made complete, or the request is partial and specifies a range wholly within
      -- the incomplete response" (RFC 9111, 3.3).
      (if isStored then all.map fun own => if own == before then after else own else all,
        if hasOwn then response else (answer after request responseTime).getD response)
    | none =>
      if canStore rules request response then
        (all.filter (fun own => !isSameKey own) ++ [Stored.of rules request response requestTime responseTime], response)
        else (all, response)

/-- A response that a server pushed, as it is stored (RFC 9113, 8.4): "Pushed responses that are cacheable (see Section 3 of
[CACHING]) can be stored by the client, if it implements an HTTP cache. […] Pushed responses that are not cacheable MUST NOT be
stored by any HTTP cache. They MAY be made available to the application separately", as `none` says. -/
def storePushed (rules : CacheRules) (request : CacheRequest) (response : Response) (now : Time) : Option Stored :=
  if canStore rules request response then some (Stored.of rules request response now now) else none

/-- The answer to a request from the pushed responses whose streams are still open, `all`. It is asked for before `look`:
"Pushed responses are considered successfully validated on the origin server (e.g., if the "no-cache" cache response directive
is present; see Section 5.2.2.4 of [CACHING]) while the stream identified by the promised stream identifier is still open" (RFC
9113, 8.4), so neither their age nor a directive makes somebody ask again. Once the stream has closed, a response is one of the
cache like others. -/
def lookPushed (all : List Stored) (request : CacheRequest) (now : Time) : Option Response := do
  guard (request.method == "GET".toUTF8 || request.method == "HEAD".toUTF8)
  answer (← chosenFor all request) request now

/-- What is left when a user wants it gone: "it is important for user agents to allow end users to control them, for example, by
allowing stored responses to be removed for some or all origin servers" (RFC 9111, 7), and "the cache is cleared or replaced
whenever the user performs privacy-maintaining actions" (RFC 9110, 17.14). -/
def clear (all : List Stored) (which : Origin → Bool) : List Stored :=
  all.filter fun own => !(own.uri.origin?.any which)

end Net.Http
