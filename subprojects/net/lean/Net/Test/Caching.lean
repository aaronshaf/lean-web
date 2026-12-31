import Net.Gen.Examples.Shown9110
import Net.Http.Cache

/-!
# Tests of the cache

The examples of RFC 5861, RFC 8246 and RFC 9213, and what RFC 9111 says of what is stored, how old it is, when it is used again,
and what a 304, a `HEAD`, a part or an unsafe request does to it.
-/

namespace Net.Test.Caching

open Net.Http

/-- Fields from their names and values. -/
def fields (own : List (String × String)) : Fields :=
  own.map fun (name, value) => field name value

/-- When all of this happens. -/
def start : Time := 784111777

/-- A request. -/
def get (headers : List (String × String) := []) (method : String := "GET") (uri : String := "https://example.org/a") :
  CacheRequest :=
  { method := method.toUTF8, uri := Uri.parse uri.toUTF8, headers := fields headers }

/-- A response, made at `start`. -/
def ok (headers : List (String × String)) (content : String := "hello") (status : Nat := 200) : Response :=
  { status, version := { major := 1, minor := 1 }, content := content.toUTF8,
    headers := fields (headers ++ [("Date", String.fromUTF8! (writeDate start)),
      ("Content-Length", toString content.utf8ByteSize)]) }

/-- A cache with one response in it. -/
def cached (response : Response) (rules : CacheRules := {}) (request : CacheRequest := get) : List Stored :=
  (take rules [] request response start start).1

/-- What a cache does so many seconds later, in short. -/
def after (all : List Stored) (seconds : Nat) (request : CacheRequest := get) (rules : CacheRules :=
  {}) (isDisconnected isReload : Bool := false) : String :=
  match look rules all request (start + seconds) isDisconnected isReload with
  | .use response => s!"{response.status} {((response.headers.value? "Age").bind String.fromUTF8?).getD ""}"
  | .useAndRevalidate response _ => s!"{response.status} and ask"
  | .revalidate conditions => s!"ask {", ".intercalate (conditions.map fun own => String.fromUTF8! own.name)}"
  | .complete conditions => s!"complete {", ".intercalate (conditions.map fun own => String.fromUTF8! own.value)}"
  | .forward => "forward"
  | .unavailable => "504"

/-- spec 069 FR6: how long a response is good, by the directives of RFC 9111, 4.2.1, 5.2.1 and 5.2.2. -/
def lifetimes_of_rfc9111 : Bool :=
  let one (value : String) (more : List (String × String) := []) := cached (ok (("Cache-Control", value) :: more))
  let tag := [("ETag", "\"x\"")]
  after (one "max-age=60") 59 == "200 59" && after (one "max-age=60") 60 == "forward" &&
    after (one "max-age=60" tag) 60 == "ask If-None-Match" &&
  after (one "MAX-AGE=\"60\"") 59 == "200 59" && after (one "max-age=x") 0 == "forward" &&
    after (one "max-age=60, max-age=5") 30 == "200 30" &&
  after (one "max-age=60" [("Expires", "0")]) 59 == "200 59" && after (cached (ok [("Expires", "0")])) 0 == "forward" &&
  after (cached (ok [("Expires", "sun, 06 nov 1994 08:50:37 gmt")])) 59 == "200 59" &&
  -- A tenth of the time since the last change, but not where there is a date.
  after (cached (ok [("Last-Modified", "Sun, 06 Nov 1994 07:49:37 GMT")])) 359 == "200 359" &&
    after (cached (ok [("Last-Modified", "Sun, 06 Nov 1994 07:49:37 GMT")])) 360 == "ask If-Modified-Since" &&
  -- What a request wants.
  after (one "max-age=60") 30 (get [("Cache-Control", "max-age=20")]) == "forward" &&
    after (one "max-age=60") 30 (get [("Cache-Control", "min-fresh=31")]) == "forward" &&
  after (one "max-age=60") 70 (get [("Cache-Control", "max-stale")]) == "200 70" &&
    after (one "max-age=60") 71 (get [("Cache-Control", "max-stale=10")]) == "forward" &&
  after (one "max-age=60, must-revalidate") 70 (get [("Cache-Control", "max-stale")]) == "forward" &&
    after (one "max-age=60") 1 (get [("Cache-Control", "no-cache")]) == "forward" &&
  after (one "max-age=60") 70 (get [("Cache-Control", "only-if-cached")]) == "504" &&
    after (one "max-age=60") 7 (get [("Cache-Control", "only-if-cached")]) == "200 7" &&
  -- Without the server.
  after (one "max-age=60") 70 get {} true == "200 70" && after (one "max-age=60, must-revalidate") 70 get {} true == "504" &&
  -- `no-cache` with and without names.
  after (one "no-cache, max-age=60" tag) 0 == "ask If-None-Match" &&
    after (one "no-cache=\"Set-Cookie\", max-age=60" [("Set-Cookie", "a=b")]) 0 == "200 0" &&
  !((one "no-cache=\"Set-Cookie\", max-age=60" [("Set-Cookie", "a=b")]).any (·.headers.has "Set-Cookie"))

#guard lifetimes_of_rfc9111

/-- spec 069 FR6: what is stored (RFC 9111, 3), by a private and by a shared cache. -/
def storage_of_rfc9111 : Bool :=
  let isStored (response : Response) (request : CacheRequest := get) (isShared : Bool := false) : Bool :=
    !(cached response { isShared } request).isEmpty
  let with_ (value : String) := ok [("Cache-Control", value)]
  isStored (ok []) && !isStored (with_ "no-store") && isStored (with_ "no-store, must-understand") &&
    !isStored (ok [] "" 201) && isStored (ok [("Cache-Control", "max-age=1")] "" 201) &&
  isStored (with_ "private") && !isStored (with_ "private") get true && isStored (with_ "private=\"X\"") get true &&
    !isStored (ok []) (get [("Cache-Control", "no-store")]) &&
  !isStored (with_ "max-age=1") (get [("Authorization", "x")]) true &&
    isStored (with_ "max-age=1, public") (get [("Authorization", "x")]) true &&
    isStored (with_ "max-age=1") (get [("Authorization", "x")]) &&
  !isStored (with_ "max-age=1") (get [] "PUT") && !isStored (with_ "max-age=1") (get [] "POST") &&
    isStored (ok [("Cache-Control", "max-age=1"), ("Content-Location", "/a")]) (get [] "POST") &&
  !isStored { ok [] with isComplete := false } (get [] "HEAD") && isStored { ok [] with isComplete := false }

#guard storage_of_rfc9111

/-- spec 069 FR6: a 304 that says `no-store` leaves nothing for another request (RFC 9111, 5.2.2.5); one with a new `ETag` and
the date that is stored updates it (4.3.4); a `HEAD` completes nothing (3.3); and `min-fresh` allows the very second
(5.2.1.3). -/
def limits_of_rfc9111 : Bool :=
  let date := ("Last-Modified", "Sun, 06 Nov 1994 07:49:37 GMT")
  let all := cached (ok [("Cache-Control", "max-age=60"), ("ETag", "\"x\""), date])
  let with_ (fields : List (String × String)) : List Stored × Response :=
    take {} all get (ok fields "" 304) (start + 100) (start + 100)
  let (none_, given) := with_ [("ETag", "\"x\""), ("Cache-Control", "no-store, max-age=600")]
  let (new, _) := with_ [("ETag", "\"y\""), date, ("Cache-Control", "max-age=600")]
  let cut := cached { ok [("ETag", "\"x\"")] with isComplete := false, content := "he".toUTF8 }
  none_.isEmpty && given.status = 200 && given.content == "hello".toUTF8 &&
  after new 300 == "200 300" && new.any (fun own => own.headers.values "ETag" == ["\"y\"".toUTF8]) &&
  after cut 0 == "complete bytes=2-, \"x\"" && after cut 0 (get [] "HEAD") == "forward" &&
  after (cached (ok [("Cache-Control", "max-age=60")])) 30 (get [("Cache-Control", "min-fresh=30")]) == "200 30"

#guard limits_of_rfc9111

/-- spec 069 FR6: what new responses do to stored ones: a 304 (RFC 9111, 4.3.4), a `HEAD` (4.3.5), an unsafe method (4.4), other
fields of a request (4.1), and a part (3.4). -/
def updates_of_rfc9111 : Bool :=
  let all := cached (ok [("Cache-Control", "max-age=60"), ("ETag", "\"x\""), ("X", "1")])
  let (new, given) := take {} all get { ok [] "" 304 with headers :=
                                                          fields [("Cache-Control", "max-age=9"), ("ETag", "\"x\""),
    ("X", "2")] } (start + 100) (start + 100)
  let isGood := given.status = 200 && given.content == "hello".toUTF8 && given.headers.values "X" == ["2".toUTF8] &&
    given.headers.values "Content-Length" == ["5".toUTF8]
  let (other, _) := take {} all get (ok [("ETag", "\"y\"")] "" 304) (start + 100) (start + 100)
  let vary := cached (ok [("Cache-Control", "max-age=60"),
    ("Vary", "Accept, X")]) {} (get [("Accept", "text/html, image/png;q=0.5")])
  let (posted, _) := take {} all (get [] "POST" "https://example.org/b") (ok [("Location", "/a"),
    ("Content-Location", "https://example.com/c")] "" 201) start start
  let (failed, _) := take {} all (get [] "POST") (ok [] "" 500) start start
  let (headed, _) := take {} all (get [] "HEAD") { ok [("ETag", "\"x\""), ("X", "3")] with content := .empty } start start
  let part := ok [("ETag", "\"x\""), ("Cache-Control", "max-age=60"), ("Content-Range", "bytes 0-1/5")] "he" 206
  let rest := ok [("ETag", "\"x\""), ("Content-Range", "bytes 2-4/5")] "llo" 206
  let partly := cached part
  let (whole, _) := take {} partly (get [("Range", "bytes=2-")]) rest start start true
  isGood && after new 105 == "200 5" && after new 110 == "ask If-None-Match" && after other 59 == "200 59" &&
  after vary 1 (get [("Accept", "image/png; q=0.5,text/html")]) == "200 1" &&
    after vary 1 (get [("Accept", "text/html")]) == "forward" &&
    after vary 1 (get [("Accept", "text/html, image/png;q=0.5"), ("X", "")]) == "forward" &&
  after (cached (ok [("Vary", "*"), ("Cache-Control", "max-age=60")])) 0 == "forward" &&
  after posted 1 == "ask If-None-Match" && after failed 1 == "200 1" &&
    (headed.head?.bind fun own => own.headers.value? "X") == some "3".toUTF8 &&
  after partly 1 == "complete bytes=2-, \"x\"" && after partly 1 (get [("Range", "bytes=0-1")]) == "206 1" &&
    after partly 1 (get [("Range", "bytes=0-2")]) == "forward" &&
  after whole 1 == "200 1" && whole.all fun own => own.content == "hello".toUTF8 && own.parts.isNone

#guard updates_of_rfc9111

/-- spec 069 FR5, FR6: a request with conditions of its own that a stored response answers (RFC 9111, 4.3.2; RFC 9110,
13.2.2). -/
def conditions_of_rfc9111 : Bool :=
  let all := cached (ok [("Cache-Control", "max-age=60"), ("ETag", "\"x\"")])
  after all 1 (get [("If-None-Match", "\"a\", W/\"x\"")]) == "304 1" &&
    after all 1 (get [("If-None-Match", "\"a\""), ("If-Modified-Since", "Sun, 06 Nov 1994 08:49:37 GMT")]) == "200 1" &&
  after all 1 (get [("If-Modified-Since", "Sun, 06 Nov 1994 08:49:37 GMT")]) == "304 1" &&
    after all 1 (get [("If-Modified-Since", "Sun, 06 Nov 1994 08:49:36 GMT")]) == "200 1" &&
  after all 1 (get [("Range", "bytes=1-2"), ("If-Range", "\"x\"")]) == "206 1" &&
    after all 1 (get [("Range", "bytes=1-2"), ("If-Range", "W/\"x\"")]) == "200 1" &&
    after all 1 (get [("Range", "bytes=9-")]) == "200 1"

#guard conditions_of_rfc9111

/-- spec 069 FR6: the examples of RFC 5861: `stale-while-revalidate` (3.1), and an error behind which a stale response stands
(4.1), for 1200 seconds behind the first 600. -/
def stale_if_error_of_rfc5861 : Bool :=
  let while_ := cached (ok [("Cache-Control", "max-age=600, stale-while-revalidate=30"), ("Content-Type", "text/plain")])
  let error := cached (ok [("Cache-Control", "max-age=600, stale-if-error=1200"), ("Content-Type", "text/plain")])
  let instead (seconds : Nat) (status : Option Nat) := (staleIfError {} error get (start + seconds) status).map fun own =>
    (own.status, own.headers.value? "Age")
  after while_ 599 == "200 599" && after while_ 630 == "200 and ask" && after while_ 631 == "forward" &&
  instead 900 (some 500) == some (200, some "900".toUTF8) && instead 1801 (some 500) == none &&
    instead 900 (some 404) == none && instead 900 none == some (200, some "900".toUTF8)

#guard stale_if_error_of_rfc5861

/-- spec 069 FR6: a reload of a response that does not change is not asked for (RFC 8246, 2), but for one that is not secured or
could be cut off (RFC 8246, 3). -/
def reload_of_rfc8246 : Bool :=
  let response := ok [("Cache-Control", "max-age=31536000, immutable")]
  let open_ := get [] "GET" "http://example.org/a"
  after (cached response) 9 get {} false true == "200 9" &&
    after (cached (ok [("Cache-Control", "max-age=31536000")])) 9 get {} false true == "forward" &&
  after (cached response {} open_) 9 open_ {} false true == "forward" &&
    after (cached { response with headers := response.headers.without ["Content-Length"] }) 9 get {} false true == "forward" &&
  after (cached response) 9 (get [("Cache-Control", "no-cache")]) {} false true == "forward"

#guard reload_of_rfc8246

/-- spec 069 FR6: the examples of RFC 9213, 2, 2.3 and 3.1: a cache with a list of targets goes by the first of them, and one
without by `Cache-Control`. -/
def targeted_fields_of_rfc9213 : Bool :=
  let cdn : CacheRules := { isShared := true, targets := ["CDN-Cache-Control"] }
  let shared : CacheRules := { isShared := true }
  let lifetime (rules : CacheRules) (own : List (String × String)) : Lifetime := lifetimeOf rules 200 (fields own) start
  let isStored (rules : CacheRules) (own : List (String × String)) : Bool := !(cached (ok own) rules).isEmpty
  lifetime cdn [("CDN-Cache-Control", "max-age=60")] == .explicit 60 &&
  lifetime cdn [("Age", "1800"), ("Cache-Control", "max-age=600"), ("CDN-Cache-Control", "max-age=3600")] == .explicit 3600 &&
    lifetime {} [("Cache-Control", "max-age=600"), ("CDN-Cache-Control", "max-age=3600")] == .explicit 600 &&
  lifetime cdn [("Cache-Control", "max-age=60, s-maxage=120"), ("CDN-Cache-Control", "max-age=600")] == .explicit 600 &&
  lifetime shared [("Cache-Control", "max-age=60, s-maxage=120"), ("CDN-Cache-Control", "max-age=600")] == .explicit 120 &&
    lifetime {} [("Cache-Control", "max-age=60, s-maxage=120")] == .explicit 60 &&
  isStored cdn [("CDN-Cache-Control", "max-age=600"), ("Cache-Control", "no-store")] &&
    !isStored shared [("CDN-Cache-Control", "max-age=600"), ("Cache-Control", "no-store")] &&
  !isStored cdn [("Cache-Control", "no-store")] && isStored cdn [("Cache-Control", "no-store"), ("CDN-Cache-Control", "none")]

#guard targeted_fields_of_rfc9213

/-- spec 069 FR23: `no-store` on a 206, on `HEAD`, or in the request must not merge into stored responses (RFC 9111, 5.2.1.5 and
5.2.2.5). -/
def no_store_merge_of_rfc9111 : Bool :=
  let etag := [("Cache-Control", "max-age=60"), ("ETag", "\"x\"")]
  let part := ok (etag ++ [("Content-Range", "bytes 0-1/5")]) "he" 206
  let partly := cached part
  let (after206, given206) :=
    take {} partly get (ok (etag ++ [("Content-Range", "bytes 2-4/5"), ("Cache-Control", "no-store")]) "llo" 206) start start
  let all := cached (ok etag)
  let (afterHead, _) := take {} all (get [] "HEAD") { ok [("ETag", "\"x\""), ("X", "9"), ("Cache-Control", "no-store")] with
    content := .empty } start start
  let (after304, _) := take {} all get (ok [("ETag", "\"x\""), ("Cache-Control", "no-store")] "" 304) start start
  let (afterReq206, _) := take {} partly (get [("Cache-Control", "no-store"), ("Range", "bytes=2-")])
    (ok [("ETag", "\"x\""), ("Content-Range", "bytes 2-4/5")] "llo" 206) start start
  let (afterReq304, _) := take {} all (get [("Cache-Control", "no-store")])
    (ok [("ETag", "\"x\""), ("Cache-Control", "max-age=600")] "" 304) (start + 100) (start + 100)
  let (staleHead, _) := take {} all (get [] "HEAD") { ok [("ETag", "\"y\""), ("X", "9"), ("Cache-Control", "no-store")] with
    content := .empty } start start
  -- Whoever asked for the whole gets it, and nothing of the second part is stored (RFC 9111, 3.3).
  after206.all (·.content == "he".toUTF8) && given206.status = 200 && given206.content == "hello".toUTF8 &&
    after206.all (·.parts.isSome) &&
    -- A HEAD that shows another response makes the stored one stale, and leaves nothing in it (RFC 9111, 4.3.5).
    after staleHead 1 == "ask If-None-Match" && staleHead.all (!·.headers.has "X") &&
    after (afterHead) 1 == "200 1" && !(afterHead.head?.bind (·.headers.value? "X")) == some "9".toUTF8 &&
    after after304 1 == "forward" &&
    after afterReq206 1 == "complete bytes=2-, \"x\"" &&
    (afterReq304.head?.bind fun own => own.headers.value? "Cache-Control") == some "max-age=60".toUTF8

#guard no_store_merge_of_rfc9111

end Net.Test.Caching
