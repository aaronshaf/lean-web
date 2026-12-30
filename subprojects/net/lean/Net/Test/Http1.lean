import Net.Gen.Examples.Rfc9112
import Net.Gen.Examples.Shown9110
import Net.Gen.Examples.Shown9112
import Net.Http.Http1

/-!
# Tests of HTTP/1.1

The requests that RFC 9112 prints, written by a client; responses that come in pieces, with bodies of each kind and with what is
wrong with them; and addresses, from the examples of RFC 3986, 5.4 and RFC 9110, 4.2.3.
-/

namespace Net.Test.Http1

open Net.Http Net.Http1

/-- A server that is known to have HTTP/1.1. -/
def new : Server := { version := some { major := 1, minor := 1 } }

/-- A sender that knows `X` and `A` to be fields for trailers. -/
def knowing : Knowledge := { trailers := ["X", "A"] }

/-- The request for an address, as text. -/
def asked (method uri : String) (isProxied isServer : Bool) (fields : Fields := []) (body : Option Sending := none)
    (server : Server := new) : Option String := do
  let uri := Uri.parse uri.toUTF8
  let own : Asked := { method := method.toUTF8, target := ← targetFor method.toUTF8 uri isProxied isServer, host := hostOf uri,
                       fields, body }
  if own.isValid server knowing then String.fromUTF8? own.write else none

/-- spec 069 FR2, FR7: the requests that RFC 9112, 3.2.1 to 3.2.4 prints, in the four forms of their target. Three of them stand
there without `Host`, which every request has. -/
def requests_of_rfc9112 : Bool :=
  let own := [asked "GET" "http://www.example.org/where?q=now" false false,
    asked "GET" "http://www.example.org/pub/WWW/TheProject.html" true false,
    asked "CONNECT" "http://www.example.com" true false, asked "OPTIONS" "http://www.example.org:8001" true true,
      asked "OPTIONS" "http://www.example.org:8001" false true]
  let withoutHost (own : String) : String :=
    "\r\n".intercalate ((own.splitOn "\r\n").filter fun line => !line.startsWith "Host: ")
  own.map (·.map withoutHost) == Examples.Rfc9112.requests.map (fun own => some (withoutHost own)) &&
    own.all (fun own => own.any fun own => (own.splitOn "\r\nHost: ").length == 2) &&
    -- What becomes of the last one at the last proxy: it stands there with its `Host`.
    ((asked "OPTIONS" "http://www.example.org:8001" false true).map fun own => own.startsWith
      ((Examples.Shown9112.messages.filter fun own => (own.splitOn ":8001").length == 2 &&
        own.startsWith "OPTIONS *").getD 0 "?"))
      == some true

#guard requests_of_rfc9112

/-- spec 069 FR7: a request without its fragment and without who asks, with `Connection` for its `TE`, and its content in chunks
with a trailer (RFC 9112, 3.2 and 7.1; RFC 9110, 7.6.1 and 10.1.4). -/
def request_in_chunks : Bool :=
  asked "POST" "http://a@b.c:80/x?y#z" false false [field "TE" "trailers"] (some (.parts ["hello".toUTF8, .empty,
    "0123456789abcdef".toUTF8] [field "X" "1"])) ==
    some "POST /x?y HTTP/1.1\r\nHost: b.c:80\r\nTE: trailers\r\nConnection: TE\r\nTrailer: X\r\n\
      Transfer-Encoding: chunked\r\n\r\n\
      5\r\nhello\r\n10\r\n0123456789abcdef\r\n0\r\nX: 1\r\n\r\n" &&
    asked "GET" "http://b.c/ x" false false == none && asked "GET" "http://b.c/" false false [field "X" "a\r\nY: b"] == none

#guard request_in_chunks

/-- spec 069 FR7: what no request may have: a line end or a length in a trailer, chunks for a server that may have nothing but
HTTP/1.0, `chunked` twice or in `TE`, codings as a field of its own, and `Proxy-Connection` (RFC 9112, 2.2, 6.1, 6.3, 7.4 and
C.2.2). -/
def requests_that_nobody_sends : Bool :=
  let parts (trailers : Fields) (codings : List String := []) : Option Sending :=
    some (.parts ["x".toUTF8] trailers (codings.map String.toUTF8))
  let refused (fields : Fields) (body : Option Sending) (server : Server := new) : Bool :=
    asked "POST" "http://a/" false false fields body server == none
  refused [] (parts [field "A" "1\r\nB: 2"]) && refused [] (parts [field "A" "1\rB"]) && refused [] (parts [field "A B" "1"]) &&
    refused [] (parts [field "Content-Length" "1"]) && !refused [] (parts [field "A" "1"]) &&
  refused [] (parts []) {} && refused [] (parts []) { version := some { major := 1, minor := 0 }, isTaken := true } &&
    !refused [] (parts []) { isTaken := true } && !refused [] (some (.known "x".toUTF8)) {} &&
  refused [] (parts [] ["chunked"]) && refused [field "Transfer-Encoding" "gzip"] none &&
    refused [field "TE" "gzip, chunked"] none &&
    !refused [field "TE" "gzip;q=0.5, trailers"] none && refused [field "Proxy-Connection" "keep-alive"] none &&
  asked "POST" "http://a/" false false [] (parts [] ["gzip"]) ==
    some "POST / HTTP/1.1\r\nHost: a\r\nTransfer-Encoding: gzip, chunked\r\n\r\n1\r\nx\r\n0\r\n\r\n"

#guard requests_that_nobody_sends

/-- spec 069 FR5, FR7: what RFC 9110 lets nobody send: a target and a host that are none by the grammar, who asks in an address
(4.2.4), a field twice that is no list (5.3), a trailer that nobody knows to be one (6.5.1), a field for everybody as an option
of the connection (7.6.1); and `Trailer` and `Keep-Alive` with their names (6.6.2, 7.6.1). -/
def messages_that_rfc9110_refuses : Bool :=
  let own (target : Target) (host : String) (fields : Fields := []) (body : Option Sending := none) : Asked :=
    { method := "GET".toUTF8, target, host := host.toUTF8, fields, body }
  let isSent (own : Asked) (known : Knowledge := {}) : Bool := own.isValid new known
  isSent (own (.origin "/a".toUTF8 none) "b.c:80") && !isSent (own (.origin "/ä\"<>".toUTF8 none) "b.c") &&
    !isSent (own (.origin "/a".toUTF8 none) "a b/c") && isSent (own .asterisk "") &&
      !isSent (own (.origin .empty none) "b.c") &&
  asked "OPTIONS" "http://u:p@a.b" true true == some "OPTIONS http://a.b HTTP/1.1\r\nHost: a.b\r\n\r\n" &&
  !isSent (own .asterisk "a" [field "Content-Type" "a/b", field "content-type" "a/c"]) &&
    isSent (own .asterisk "a" [field "Accept" "a/b", field "accept" "a/c"]) &&
    !isSent (own .asterisk "a" [field "X" "1", field "X" "2"]) &&
    isSent (own .asterisk "a" [field "X" "1", field "X" "2"]) { lists := ["X"] } &&
  !isSent (own .asterisk "a" [] (some (.parts [] [field "Content-Length" "5"]))) &&
    !isSent (own .asterisk "a" [] (some (.parts [] [field "Digest" "5"]))) &&
    isSent (own .asterisk "a" [] (some (.parts [] [field "Digest" "5"]))) { trailers := ["Digest"] } &&
  !isSent (own .asterisk "a" [field "Connection" "cache-control"]) &&
    isSent (own .asterisk "a" [field "Connection" "close, x"]) &&
  asked "GET" "http://a/" false false [field "Keep-Alive" "5"] ==
    some "GET / HTTP/1.1\r\nHost: a\r\nKeep-Alive: 5\r\nConnection: Keep-Alive\r\n\r\n" &&
  heardFields [field "Keep-Alive" "5", field "X" "1"] == [field "X" "1"] &&
    (heardFields [field "Keep-Alive" "5", field "Connection" "keep-alive"]).length == 2

#guard messages_that_rfc9110_refuses

/-- spec 069 FR7: what a client says of the connection: `close` in every request when it keeps none open, and `keep-alive` to a
server that has only HTTP/1.0 and no proxy before it (RFC 9112, 9.3 and C.2.2). -/
def habits_of_a_client : Bool :=
  let own : Asked := { method := "GET".toUTF8, target := .asterisk, host := .empty, fields := [field "TE" "gzip"] }
  let old : Server := { version := some { major := 1, minor := 0 } }
  let says (habit : Habit) (server : Server) (isProxied : Bool := false) (own : Asked := own) : Option String :=
    ((own.withHabit habit server isProxied).fields.value? "Connection").bind String.fromUTF8?
  says { persists := false } new == some "close" && says {} new == none &&
    says { asksToKeepAlive := true } old == some "keep-alive" &&
    says { asksToKeepAlive := true } old true == none && says { asksToKeepAlive := true } new == none &&
    says { alwaysSaysKeepAlive := true } new == some "keep-alive" &&
    says { persists := false } new false { own with fields := [field "Connection" "close"] } == some "close" &&
    says { persists := false } new false { own with fields := [field "Connection" "Keep-Alive, TE"] } == some "TE, close"

#guard habits_of_a_client

/-- An event, in short. -/
def short : Event → String
  | .interim head => s!"interim {head.status}"
  | .response own =>
    let one (own : Field) : String := String.fromUTF8! own.name ++ "=" ++ String.fromUTF8! own.value
    s!"{own.status} [{", ".intercalate (own.headers.map one)}] {String.fromUTF8! own.content} [{",
      ".intercalate (own.trailers.map one)}]{if own.isComplete then "" else " cut"}"
  | .tunnel head bytes => s!"tunnel {head.status} {bytes.size}"
  | .switched head bytes => s!"switched {head.status} {bytes.size}"
  | .failed _ => "failed"
  | .unanswered own => s!"unanswered {String.fromUTF8! own.method}"

/-- What a client sees behind requests with these methods when these bytes come, all at once or one after the other, and then
the end of the connection. -/
def seen (methods : List String) (bytes : String) (ending : Option Ending := none) : List String :=
  let sent := methods.foldl (fun (own : Connection) method =>
    own.sent { method := method.toUTF8, target := .asterisk, host := .empty, fields := [] }) {}
  let ended (own : Connection × List Event) : List Event := own.2 ++ (ending.map fun ending => (own.1.ended ending).2).getD []
  let once := ended (sent.received bytes.toUTF8)
  let step (now : Connection × List Event) (b : UInt8) : Connection × List Event :=
    let (own, more) := now.1.received ⟨#[b]⟩
    (own, now.2 ++ more)
  let slowly := ended (bytes.toUTF8.toList.foldl step (sent, []))
  if once == slowly then once.map short else ["not the same in pieces"]

/-- spec 069 FR7: bodies in chunks, with a length, without any and up to the end of the connection (RFC 9112, 6.3), interim
responses, several responses one behind the other (9.2), and those that are cut off (8); the same whether the bytes come at once
or one by one. -/
def responses_of_http1 : Bool :=
  seen ["GET", "GET"] "HTTP/1.1 100 Continue\r\n\r\n\
      HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5;a=b\r\nhello\r\nA\r\n0123456789\r\n\
      0\r\nX: y\r\n\r\nHTTP/1.1 204 \r\n\r\n" ==
    ["interim 100", "200 [Transfer-Encoding=chunked] hello0123456789 [X=y]", "204 []  []"] &&
  seen ["HEAD"] "HTTP/1.1 200 OK\r\nContent-Length: 5\r\nConnection: close\r\n\r\n" ==
    ["200 [Content-Length=5, Connection=close]  []"] &&
  seen ["GET", "PUT"] "HTTP/1.0 200\r\nA: b\r\n  c\r\n\r\nxyz" (some .orderly) == ["200 [A=b c] xyz []", "unanswered PUT"] &&
    seen ["GET"] "HTTP/1.1 200 OK\r\n\r\nxyz" (some .broken) == ["200 [] xyz [] cut"] &&
  seen ["GET"] "HTTP/1.1 200 OK\r\nContent-Length: 9\r\n\r\nxyz" (some .orderly) == ["200 [Content-Length=9] xyz [] cut"] &&
    seen ["GET"] "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nxyz\r\n" (some .orderly) ==
    ["200 [Transfer-Encoding=chunked] xyz [] cut"] &&
      seen ["GET"] "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\
      Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n\r\n" == ["200 [Content-Length=3, Transfer-Encoding=chunked] x []"] &&
  seen ["CONNECT"] "HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n" == ["tunnel 200 0"] &&
    seen ["GET"] "HTTP/1.1 101 Switching Protocols\r\n\
      Upgrade: websocket\r\nConnection: upgrade\r\n\r\n" == ["switched 101 0"]

#guard responses_of_http1

/-- spec 069 FR7: what a client knows while a response comes and when it is not the last one: no request more behind `close` or
an HTTP/1.0 without `keep-alive` as soon as the fields are there, every request that waits behind them is `unanswered`, and so
are those behind a fault, a tunnel or another protocol; no request behind another on a connection that comes after a lost one
(RFC 9112, 9.3, 9.3.2 and 9.6). -/
def requests_behind_the_last_response : Bool :=
  let sent (methods : List String) : Connection := methods.foldl (fun (own : Connection) method =>
    own.sent { method := method.toUTF8, target := .asterisk, host := .empty, fields := [] }) {}
  let after (methods : List String) (bytes : String) : Connection := ((sent methods).received bytes.toUTF8).1
  !(after ["GET"] "HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 5\r\n\r\nhe").canSend true &&
    !(after ["GET"] "HTTP/1.0 200 OK\r\nContent-Length: 5\r\n\r\nhe").canSend true &&
    (after ["GET"] "HTTP/1.0 200 OK\r\nConnection: keep-alive\r\nContent-Length: 5\r\n\r\nhe").canSend true &&
    (after ["GET"] "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nhe").canSend true &&
  seen ["GET", "HEAD", "PUT"] "HTTP/1.1 204 No\r\nConnection: close\r\n\r\n" (some .orderly) ==
    ["204 [Connection=close]  []", "unanswered HEAD", "unanswered PUT"] &&
  seen ["GET", "HEAD", "PUT"] "nonsense\r\n" == ["failed", "unanswered HEAD", "unanswered PUT"] &&
  seen ["CONNECT", "GET"] "HTTP/1.1 200 OK\r\n\r\n" == ["tunnel 200 0", "unanswered GET"] &&
  !{ sent ["GET"] with isAfterLoss := true }.canSend true && { sent [] with isAfterLoss := true }.canSend true &&
    ((after ["GET"] "HTTP/1.1 204 No\r\n\r\n").server.isNew && (after ["GET"] "HTTP/1.0 204 No\r\n\r\n").server.isOld)

#guard requests_behind_the_last_response

/-- spec 069 FR7: a client that stops: a closure alert before it closes, waiting for the other one or not, and an error with
`close` while it is still sending (RFC 9112, 9.5 and 9.8). -/
def ends_of_a_client : Bool :=
  let head (status : Nat) (fields : Fields) : Head :=
    { version := {major := 1, minor := 1}, status, reason := .empty, headers := fields }
  closing true true == [.closureAlert, .awaitsAlert, .closes] && closing true false == [.closureAlert, .closes] &&
    closing false true == [.closes] && whenEnded true == [.closureAlert, .closes] &&
  whileSending (head 413 [field "Connection" "close"]) true == [.stopsSending, .closureAlert, .closes] &&
    whileSending (head 413 []) true == [] && whileSending (head 200 [field "Connection" "close"]) false == []

#guard ends_of_a_client

/-- spec 069 FR7: what the parameters of `message/http` say, and else the first line (RFC 9112, 10.1). -/
def kinds_of_messages : Bool :=
  let kind (parameters : List (String × String)) (own : String) : Option Version × Option MessageType :=
    messageKind (parameters.map fun (name, value) => (name.toUTF8, value.toUTF8)) own.toUTF8.toList
  let version (minor : Nat) : Option Version := some { major := 1, minor }
  kind [] "GET / HTTP/1.1\r\n" == (version 1, some .request) && kind [] "HTTP/1.0 200 OK\r\n" == (version 0, some .response) &&
    kind [("version", "1.0"), ("MsgType", "response")] "x\r\n" == (version 0, some .response) && kind [] "x" == (none, none)

#guard kinds_of_messages

/-- spec 069 FR1, FR7: lengths that differ, that are none, or that are there twice, chunks without a size or with other bytes
behind them, a line that is no status line, a name with a space or none at all, a CR alone, and bytes that nobody asked for. -/
def faults_of_http1 : Bool :=
  let failed (bytes : String) (methods : List String := ["GET"]) : Bool := (seen methods bytes).getLast? == some "failed"
  failed "HTTP/1.1 200 OK\r\nContent-Length: 3, 4\r\n\r\n" && failed "HTTP/1.1 200 OK\r\nContent-Length: -1\r\n\r\n" &&
    !failed "HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 3\r\n\r\nxyz" &&
  failed "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nx\r\n" &&
    failed "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\nxy\r\n" && failed "nonsense\r\n" &&
    failed "HTTP/1.1 20 OK\r\n\r\n" &&
  failed "HTTP/1.1 200 OK\r\nA : b\r\n\r\n" && failed "HTTP/1.1 200 OK\r\n: b\r\n\r\n" &&
    failed "HTTP/1.1 200 OK\r\nA\r\n\r\n" && failed "HTTP/1.1 200 OK\r\nA: b\rc\r\n\r\n" &&
    failed "HTTP/1.1 200 OK\r\n A: b\r\n\r\n" &&
  failed "x" [] && seen [] "\r\n" == [] &&
  -- A CR in the phrase, and parameters of a coding that has none (RFC 9112, 2.2, 7.1 and 7.2).
  failed "HTTP/1.1 200 O\rK\r\n\r\n" && !failed "HTTP/1.1\r200\rOK\r\n\r\n" &&
    failed "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked;a=b\r\n\r\n1\r\nx\r\n0\r\n\r\n" &&
    failed "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip;a=b, chunked\r\n\r\n" &&
  (match statusLine { rejectsBareCr := false } "HTTP/1.1 200 O\rK".toUTF8.toList with
    | .ok (_, _, reason) => reason == "O K".toUTF8
    | .error _ => false) &&
  -- In a message of HTTP/1.0 the chunks are still in the content (RFC 9112, 6.1).
  (match begin {} "GET".toUTF8 "HTTP/1.0 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n".toUTF8.toList with
    | .done own _ => (leftCodings own.head own.length).map (·.name) == ["chunked".toUTF8, "gzip".toUTF8]
    | _ => false) &&
  (match begin {} "GET".toUTF8 "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip, chunked\r\n\r\n".toUTF8.toList with
    | .done own _ => (leftCodings own.head own.length).map (·.name) == ["gzip".toUTF8]
    | _ => false)

#guard faults_of_http1

/-- spec 069 FR5: addresses from a reference (RFC 3986, 5.4.1 and 5.4.2), the ones that are the same (RFC 9110, 4.2.3), and
origins (RFC 9110, 4.3.1). -/
def addresses_of_rfc3986 : Bool :=
  let base := Uri.parse "http://a/b/c/d;p?q".toUTF8
  let all := [("g:h", "g:h"), ("g", "http://a/b/c/g"), ("./g", "http://a/b/c/g"), ("g/", "http://a/b/c/g/"),
    ("/g", "http://a/g"), ("//g", "http://g"), ("?y", "http://a/b/c/d;p?y"), ("g?y", "http://a/b/c/g?y"),
    ("#s", "http://a/b/c/d;p?q#s"), ("g#s", "http://a/b/c/g#s"), ("g?y#s", "http://a/b/c/g?y#s"), (";x", "http://a/b/c/;x"),
      ("g;x", "http://a/b/c/g;x"), ("g;x?y#s", "http://a/b/c/g;x?y#s"), ("", "http://a/b/c/d;p?q"),
    (".", "http://a/b/c/"), ("./", "http://a/b/c/"), ("..", "http://a/b/"), ("../", "http://a/b/"), ("../g", "http://a/b/g"),
      ("../..", "http://a/"), ("../../", "http://a/"), ("../../g", "http://a/g"),
    ("../../../g", "http://a/g"), ("../../../../g", "http://a/g"), ("/./g", "http://a/g"), ("/../g", "http://a/g"),
      ("g.", "http://a/b/c/g."), (".g", "http://a/b/c/.g"), ("g..", "http://a/b/c/g.."), ("..g", "http://a/b/c/..g"),
    ("./../g", "http://a/b/g"), ("./g/.", "http://a/b/c/g/"), ("g/./h", "http://a/b/c/g/h"), ("g/../h", "http://a/b/c/h"),
      ("g;x=1/./y", "http://a/b/c/g;x=1/y"), ("g;x=1/../y", "http://a/b/c/y"),
    ("g?y/./x", "http://a/b/c/g?y/./x"), ("g?y/../x", "http://a/b/c/g?y/../x"), ("g#s/./x", "http://a/b/c/g#s/./x"),
      ("g#s/../x", "http://a/b/c/g#s/../x"), ("http:g", "http:g")]
  let same := ["http://example.com:80/~smith/home.html", "http://EXAMPLE.com/%7Esmith/home.html",
    "http://EXAMPLE.com:/%7esmith/home.html"]
  all.all (fun (reference, target) => (base.resolve (Uri.parse reference.toUTF8)).write == target.toUTF8) &&
    same.all (fun own => (Uri.parse own.toUTF8).normal.write == "http://example.com/~smith/home.html".toUTF8) &&
    ((Uri.parse "https://Example.Com/happy.js".toUTF8).origin?.map Origin.write) == some "https://example.com:443".toUTF8 &&
      (Uri.parse "http:///x".toUTF8).origin? == none

#guard addresses_of_rfc3986

/-- spec 069 FR5: a date in its three forms, and as it is written (RFC 9110, 5.6.7); a year of two digits is one that is not
more than 50 years ahead. -/
def dates_of_rfc9110 : Bool :=
  let now : Time := 1798621211
  let read (own : String) (isLenient : Bool := false) : Option Time := readDate now own.toUTF8 isLenient
  ["Sun, 06 Nov 1994 08:49:37 GMT", "Sunday, 06-Nov-94 08:49:37 GMT", "Sun Nov  6 08:49:37 1994"].all (fun own =>
    read own == some 784111777) && writeDate 784111777 == "Sun, 06 Nov 1994 08:49:37 GMT".toUTF8 &&
    read "sun, 06 nov 1994 08:49:37 gmt" == none && read "sun, 06 nov 1994 08:49:37 gmt" true == some 784111777 &&
      read "0" == none &&
    (read "Friday, 01-Jan-76 00:00:00 GMT").map writeDate == some "Wed, 01 Jan 2076 00:00:00 GMT".toUTF8 &&
      (read "Friday, 01-Jan-77 00:00:00 GMT").map writeDate == some "Sat, 01 Jan 1977 00:00:00 GMT".toUTF8 &&
    ([-719162 * 86400, -86400, 0, 951782400, 4102444800].all fun time =>
      read (String.fromUTF8! (writeDate time)) == some time) &&
  -- More than 50 years ahead or not, by the date and not by a number of days; and days and times that there are none of.
  (let now : Time := 784111777
   (readDate now "Sunday, 06-Nov-44 08:49:37 GMT".toUTF8).map writeDate == some "Sun, 06 Nov 2044 08:49:37 GMT".toUTF8 &&
    (readDate now "Monday, 06-Nov-44 08:49:38 GMT".toUTF8).map writeDate == some "Mon, 06 Nov 1944 08:49:38 GMT".toUTF8 &&
    (readDate now "Saturday, 05-Nov-44 08:49:37 GMT".toUTF8).map writeDate == some "Sat, 05 Nov 2044 08:49:37 GMT".toUTF8) &&
  ["Mon, 31 Feb 2000 00:00:00 GMT", "Tue, 29 Feb 2000 25:00:00 GMT", "Tue, 29 Feb 2000 00:60:00 GMT",
    "Tue, 29 Feb 2000 00:00:61 GMT", "Thu, 29 Feb 1900 00:00:00 GMT"].all (fun own => read own == none) &&
    (read "Tue, 29 Feb 2000 23:59:60 GMT").isSome

#guard dates_of_rfc9110

/-- spec 069 FR5: the messages that RFC 9110 prints as responses are ones. -/
def responses_of_rfc9110 : Bool :=
  let all := Examples.Shown9110.messages.filter fun own => own.startsWith "HTTP/"
  let statuses := all.map fun own => match head {} (own.toUTF8.toList ++ "\r\n".toUTF8.toList) with
    | .done own _ => own.status
    | _ => 0
  statuses == [200, 101, 200, 200, 206, 206, 206, 416, 426]

#guard responses_of_rfc9110

end Net.Test.Http1
