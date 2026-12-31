import Net.Http.Cache
import Net.Http.Http2Connection
import Net.Run.Read
import Net.Run.Values

/-!
# What a client does, and its cache

`ask` is one of these:

- `redirect` has the request that was `wanted` (`method`, `uri`, `fields`, `own` for those that are of this request only, and
  `content`), the `status` and the `fields` that came, how often it was redirected before, `count`, and whether it `isRepeated`.
  `behavior` has the names of `Net.Http.Behavior`. The answer says what comes next, and with which request.
- `result` says of a response to `method` and `uri` whose content that is and where what was made is, and `sent` whose the
  content of a request is.
- `isFor` says whether a certificate with `names` and `addresses` is for a `uri` on a connection to `peer`, in which `version`,
  and what happens if not (`hasUser`).
- `describe` gives the fields that a client says of itself: `from`, `products`, `languages`, `types`, `isConservative`, and
  `referer` for a `target`, as much of it as is `told`.
- `conditions` gives a client's own conditions, and `isMet` what a stored response says to those of a request.
- `route` says where a request goes that a `proxy` may take, which names go into the handshakes on that way, whether one more
  connection may be made beside those that are `open`, when `most` are allowed, and whether the request can go out now.
- `parts` puts pieces of a content together, `add` one after the other; `new` and `stored`, `[<status>, <fields>]`, are the
  responses that they came with, whose fields are put together too.
- `cache` begins a cache with its `rules`; `look` asks it for a request at `now`, `store` gives it a response (`sentAt`,
  `receivedAt`), `head` the fields of a `HEAD`, `invalidate` some addresses, `clear` an origin; `push` and `lookPushed` are
  for what a server sent without being asked, and `staleIfError` is for an answer that did not come.
-/

namespace Net.Run

open Protocol (Json)
open Net.Http

/-! ## Decisions -/

def behavior (r : Json) : Except String Behavior := do
  let own : Behavior := {}
  let r ← r.getD "behavior" some (.obj [])
  r.only ["changesPost", "mostRedirects", "redirectsUnsafe", "repeatsAfterTimeout", "repeatsMisdirected",
    "asksForWrongCertificates", "checksIdentity", "waitsForContinue"]
  return {
    changesPost := ← flag r "changesPost" own.changesPost, mostRedirects := ← r.getD "mostRedirects" Json.nat? own.mostRedirects
    redirectsUnsafe := ← flag r "redirectsUnsafe" own.redirectsUnsafe
    repeatsAfterTimeout := ← flag r "repeatsAfterTimeout" own.repeatsAfterTimeout
    repeatsMisdirected := ← flag r "repeatsMisdirected" own.repeatsMisdirected
    asksForWrongCertificates := ← flag r "asksForWrongCertificates" own.asksForWrongCertificates
    checksIdentity := ← flag r "checksIdentity" own.checksIdentity
    waitsForContinue := ← r.getD "waitsForContinue" Json.nat? own.waitsForContinue }

def wanted (r : Json) : Except String Wanted :=
  return { method := ← bytes r "method", uri := ← uri r "uri", headers := ← fields r, own := ← fields r "own"
           content := ← bytes? r "content" }

def wantedOf (own : Wanted) : Json :=
  .obj [("method", .ofBytes own.method), ("uri", ofUri own.uri), ("fields", ofFields own.headers), ("own", ofFields own.own),
    ("content", ofOption .ofBytes own.content)]

def redirect (r : Json) : Answer := do
  let wanted ← wanted (← r.get "wanted" some)
  let behavior ← behavior r
  let count ← r.getD "count" Json.nat? 0
  let reaction := Reaction.of behavior count (← flag r "isRepeated") wanted (← nat r "status") (← fields r)
  let next : Option Wanted := match reaction with
    | .redirect own | .withoutExpectation own | .onNewConnection own | .again own | .withLength own => some own
    | _ => none
  return .obj [("does", named reaction), ("next", ofOption wantedOf next),
    ("sendsNow", .bool (sendsNow behavior (← flag r "hasCome") (← r.getD "waited" Json.nat? 0)))]

def result (r : Json) : Answer := do
  let method ← bytes r "method"
  let uri ← uri r "uri"
  let status ← nat r "status"
  let headers ← fields r
  let isTarget (own : Bytes) : Bool := (uri.resolve (Uri.parse own)).isSame uri
  let of (own : Identified) : List (String × Json) := ("content", named own) :: match own with
    | .claimed at_ => [("claimed", .ofBytes at_)]
    | _ => []
  return .obj (of (Identified.of method status headers isTarget) ++ [("created", ofUri (created uri headers)),
    ("isAtTarget", .bool (isAtTarget uri status headers)), ("goesOnSending", .bool (goesOnSending status headers))])

def isFor (r : Json) : Answer := do
  let origin ← match (← uri r "uri").origin? with
    | some own => pure own
    | none => throw "`uri` has no origin"
  let some peerOrigin := (← uri r "peer").origin? | throw "`peer` has no origin"
  let some addresses := (← r.getD "addresses" Json.arr? []).mapM Json.hex? | throw "an address is in hexadecimal digits"
  let identities : Identities := { names := (← strings r "names").map String.toUTF8, addresses }
  let reachable ← strings r "reachable"
  let peer : Peer := { origin := peerOrigin, identities := some identities
                       isReachable := fun host => reachable.any (·.toUTF8 == host) }
  -- The rules for names with a wildcard are those of RFC 9525, which is not written yet.
  let isNamed (pattern host : Bytes) : Bool := lower pattern == lower host
  let version : Version := { major := ← r.getD "version" Json.nat? 1, minor := 1 }
  return .obj [("matches", .bool ((Reference.of origin.host).matches isNamed identities)),
    ("isAuthoritative", .bool (peer.isAuthoritative isNamed version origin)),
    ("isGoodFor", .bool (Http2.canReuse isNamed (← flag r "isProxy") peer origin)),
    ("otherwise", named (Unverified.of (← behavior r) (← flag r "hasUser")))]

def describe (r : Json) : Answer := do
  let some products := (← r.getD "products" Json.arr? []).mapM (fun
    | .arr (name :: version :: comments) => do
      return ({ name := ← name.bytes?, version := version.bytes?, comments := ← comments.mapM Json.bytes? } : Product)
    | _ => none) | throw "a product is a list"
  let some languages := (← r.getD "languages" Json.arr? []).mapM (fun
    | .arr [name, .num (.ofNat weight)] => name.bytes?.map (·, weight)
    | _ => none) | throw "a language has its weight"
  let own : Disclosure := {
    from_ := ← bytes? r "from", products, languages, types := (← bytes? r "types").elim [] accepted
    isConservative := ← flag r "isConservative" }
  let referer ← match r.field? "target" with
    | none => pure none
    | some _ => do
      let told ← oneOf [("whole", Told.whole), ("origin", .origin), ("nothing", .nothing)] r "told"
      pure (refererFor ((← bytes? r "referer").map Uri.parse) (← uri r "target") told (← flag r "isAllowed"))
  let sensitive := (← strings r "sensitive").map String.toUTF8
  return .obj [("fields", ofFields own.fields), ("referer", ofOption .ofBytes referer),
    ("trace", ofFields (traceFields (← fields r "own") (sensitive.contains ·)))]

def conditionsOf (r : Json) : Answer := do
  let tags := (← bytes? r "tags").bind Tags.parse
  let headers ← fields r
  let stored := Validators.of (← r.getD "now" Json.int? 0) headers (← fields r "trailers")
  return .obj [("fields", ofFields (precondition tags (← r.getD "unmodifiedSince" (fun own => own.int?.map some) none)
      (← r.getD "modifiedSince" (fun own => own.int?.map some) none))),
    ("again", ofFields (revalidation [headers])), ("ifRange",
      ofFields (ifRange? stored (headers.value? "Last-Modified")).toList),
    ("hasStrong", .bool stored.hasStrong), ("contentType", ofFields (withContentType ((← bytes? r "type").bind MediaType.parse)
      (← bytes? r "content") headers))]

def isMet (r : Json) : Answer := do
  let now ← time r "now"
  let stored := Validators.of now (← fields r "stored") (← fields r "trailers")
  return .obj [("does", named (evaluate now (← bytes r "method") (← fields r) stored)),
    ("isStrong", .bool (stored.isSameStrong (Validators.of now (← fields r "stored")))),
    ("canCombine", .bool (canCombine (Validators.of now (← fields r)) stored))]

def route (r : Json) : Answer := do
  let proxy := (← bytes? r "proxy").bind fun own => (Uri.parse own).origin?
  let without ← strings r "without"
  let proxyFor (uri : Uri) : Option Origin := if uri.origin?.any fun own => without.any (·.toUTF8 == own.host) then none
    else proxy
  let some way := Route.of proxyFor (← uri r "uri") (← flag r "needsTunnel") | return .null
  let (is, first) : List (String × Json) × Origin := match way with
    | .direct to => ([("is", .str "direct"), ("to", originOf to)], to)
    | .proxy at_ => ([("is", .str "proxy"), ("at", originOf at_)], at_)
    | .tunnel at_ to => ([("is", .str "tunnel"), ("at", originOf at_), ("to", originOf to)], to)
  return .obj (is ++ [("serverNames", .arr (way.serverNames.map (ofOption .ofBytes))),
    ("mayConnect", .bool (Http1.mayConnect (← r.getD "most" Json.nat? 6) (← r.getD "open" Json.nat? 0))),
    ("mayBegin", .bool (Http1.mayBegin first (← flag r "isConnected") (← flag r "isSecured")))])

def parts (r : Json) : Answer := do
  let some pieces := (← r.get "add" Json.arr?).mapM (fun
    | .arr [.num (.ofNat first), content] => content.bytes?.map (first, ·)
    | _ => none) | throw "a piece is `[<first>, <bytes>]`"
  let begun : Partial := { length := ← nat? r "length", pieces := [] }
  let own := pieces.foldl (fun (own : Partial) (first, bytes) => own.add first bytes) begun
  let shown := own.response? { major := 1, minor := 1 } (← fields r)
  let response : Json → Option (Nat × Fields)
    | .arr [.num (.ofNat status), own] => (fields (.obj [("fields", own)])).toOption.map (status, ·)
    | _ => none
  let new ← r.getD "new" (fun own => (response own).map some) none
  let stored ← r.getD "stored" (fun own => own.arr?.bind (·.mapM response)) []
  return .obj [("pieces", .arr (own.pieces.map fun (first, bytes) => .arr [ofNat first, .ofBytes bytes])),
    ("whole", ofOption .ofBytes own.whole?), ("prefix", ofOption .ofBytes own.prefix?), ("response", ofOption ofResponse shown),
    ("fields", ofOption (fun new => ofFields (combinedFields new stored)) new)]

/-- Credentials that a client remembers, each `[<uri>, <realm>, <credentials>]`: those for an address, and what is left without
the ones of an origin. -/
def remembered (r : Json) : Answer := do
  let some all := (← r.get "all" Json.arr?).mapM (fun
    | .arr [uri, realm, credentials] => do
      return ({ space := { origin := ← (Uri.parse (← uri.bytes?)).origin?, realm := realm.bytes? }
                credentials := ← credentials.bytes? } : Remembered)
    | _ => none) | throw "credentials have an address, a realm and a value"
  let some origin := (← uri r "uri").origin? | throw "`uri` has no origin"
  let shown (own : Remembered) : Json := .arr [originOf own.space.origin, ofOption .ofBytes own.space.realm,
    .ofBytes own.credentials]
  return .obj [("credentials", ofOption .ofBytes (Remembered.for? all origin)),
    ("left", .arr ((Remembered.discard all (· == origin)).map shown))]

def decisions : List (String × (Json → Answer)) := [
  ("redirect", redirect), ("result", result), ("isFor", isFor), ("describe", describe), ("conditions", conditionsOf),
    ("isMet", isMet),
  ("route", route), ("parts", parts), ("remembered", remembered),
  ("sent", fun r => return named (Identified.ofRequest (← bytes? r "content") (← fields r))),
  ("merge", fun r => do
    let (headers, trailers) := merged (← strings r "mergeable") (← fields r) (← fields r "trailers")
    return .obj [("fields", ofFields headers), ("trailers", ofFields trailers),
      ("names", .arr ((trailerNames headers).map .ofBytes)),
      ("takesTrailers", .bool (takesTrailers (← fields r)))]),
  ("heard", fun r => return ofFields (heardFields (withDate (← r.getD "now" Json.int? 0) (← fields r)))),
  ("message", fun r => do
    let content := (← bytes r "value").toList
    let parameters := (withParameters ((← bytes? r "type").getD .empty)).2
    let (version, kind) := Http1.messageKind parameters content
    return .obj [("version", ofOption (fun (own : Version) => .arr [ofNat own.major, ofNat own.minor]) version),
      ("kind", ofOption named kind), ("head", match Http1.messageHead content with
        | .done own _ => ofFields own.headers
        | .more => .str "more"
        | .wrong why => named why)])]

/-! ## The cache -/

/-- What a cache has: its rules, what is stored, and what a server has sent before it was asked for. -/
structure CacheState where
  rules : CacheRules := {}
  stored : List Stored := []
  pushed : List Stored := []

def rules (r : Json) : Except String CacheRules := do
  let own : CacheRules := {}
  let r ← r.getD "rules" some (.obj [])
  r.only ["isShared", "targets", "mostGuessed", "hearsImmutable", "servesStale", "hasClock", "storesParts"]
  return { own with
    isShared := ← flag r "isShared", targets := ← strings r "targets"
    mostGuessed := ← r.getD "mostGuessed" Json.nat? own.mostGuessed,
      hearsImmutable := ← flag r "hearsImmutable" own.hearsImmutable
    servesStale := ← flag r "servesStale" own.servesStale, hasClock := ← flag r "hasClock" own.hasClock
    storesParts := ← flag r "storesParts" own.storesParts }

def cacheRequest (r : Json) : Except String CacheRequest :=
  return { method := (← bytes? r "method").getD "GET".toUTF8, uri := ← uri r "uri"
           partition := (← bytes? r "partition").getD .empty, headers := ← fields r "request" }

def lookupOf : Lookup → Json
  | .use own => .obj [("does", .str "use"), ("response", ofResponse own)]
  | .useAndRevalidate own request =>
    .obj [("does", .str "useAndRevalidate"), ("response", ofResponse own), ("request", ofFields request)]
  | .revalidate request => .obj [("does", .str "revalidate"), ("request", ofFields request)]
  | .complete request => .obj [("does", .str "complete"), ("request", ofFields request)]
  | .forward => .obj [("does", .str "forward")]
  | .unavailable => .obj [("does", .str "unavailable"), ("response", ofResponse unavailable)]

/-- What is stored, short: the address, the status, how old it is at `now`, how long it is good and whether that is over. -/
def storedOf (rules : CacheRules) (now : Time) (own : Stored) : Json :=
  let lifetime := own.lifetime rules
  .obj [("method", .ofBytes own.method), ("uri", ofUri own.uri), ("status", ofNat own.status), ("age", ofNat (own.age now)),
    ("lifetime", .arr [named lifetime, ofNat lifetime.seconds]), ("isFresh", .bool (own.isFresh rules now)),
    ("staleness", ofNat (own.staleness rules now)), ("fields", ofFields own.headers), ("size", ofNat own.content.size),
    ("isWhole", .bool own.parts.isNone), ("needsValidation", .bool (own.needsValidation rules)),
    ("forbidsStale", .bool (own.forbidsStale rules))]

/-- The answer of a cache, and the cache behind it; `none` for a request that is none of a cache. -/
def askCache (own : CacheState) (r : Json) : Except String (Option (Json × CacheState)) := do
  let now ← r.getD "now" Json.int? 0
  match ← r.get "ask" Json.str? with
  | "cache" => return some (.obj [], { rules := ← rules r })
  | "look" =>
    let request ← cacheRequest r
    -- What was pushed counts first, as long as its stream is open.
    let asked := look own.rules own.stored request now (← flag r "isDisconnected") (← flag r "isReload")
    let lookup := (lookPushed own.pushed request now).elim asked .use
    return some (lookupOf lookup, own)
  | "store" =>
    let request ← cacheRequest r
    let received ← response r
    let responseTime ← r.getD "receivedAt" Json.int? now
    let requestTime ← r.getD "sentAt" Json.int? responseTime
    let (stored, shown) := take own.rules own.stored request received requestTime responseTime (← flag r "hasOwn")
    return some (.obj [("response", ofResponse shown), ("stored", .arr (stored.map (storedOf own.rules responseTime)))],
      { own with stored })
  | "head" =>
    let stored := takeHead own.rules own.stored (← cacheRequest r) (← fields r) now now
    return some (.arr (stored.map (storedOf own.rules now)), { own with stored })
  | "push" =>
    let pushed := storePushed own.rules (← cacheRequest r) (← response r) now
    return some (.bool pushed.isSome, { own with pushed := own.pushed ++ pushed.toList })
  | "pushIsOver" => return some (.obj [], { own with stored := own.stored ++ own.pushed, pushed := [] })
  | "staleIfError" =>
    let own' := staleIfError own.rules own.stored (← cacheRequest r) now (← nat? r "status")
    return some (ofOption ofResponse own', own)
  | "invalidate" =>
    let stored := invalidate own.stored ((← strings r "uris").map fun one => Uri.parse one.toUTF8)
    return some (.arr (stored.map (storedOf own.rules now)), { own with stored })
  | "clear" =>
    let origin := (← uri r "uri").origin?
    return some (.obj [], { own with stored := clear own.stored fun one => some one == origin })
  | _ => return none

end Net.Run
