import Net.Http.Http1
import Net.Http.Http2Departures

/-!
# How Node 26.15.1 speaks HTTP

Its `http` reads with llhttp 9.5.0, and its `http2` with nghttp2 1.71.0. `cargo xtask differential net/http1` and `net/http2`
compare these values with it.
-/

namespace Net.Node

open Net.Http1

/-- What llhttp does where RFC 9112 lets it choose, when it is not told to be lenient. -/
def reader : Reader := {
  takesLf := false, takesAnySpace := false, isStrictLength := true, rejectsBothLengths := true
  rejectsCodingParameters := false }

/-- Where it, or the client of Node behind it, does not go by the text. -/
def departures : Departures := {
  skipsLinesBefore := true
  versions := some [⟨0, 9⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩]
  refusesFolds := true, refusesControls := true, checksExtensions := true, mostLength := some (2 ^ 64 - 1)
  mostHead := some (16 * 1024), mostExtensions := some (16 * 1024), mostFields := some 1000
  checksAllLengths := true, refusesNoCoding := true, splitsAnywhere := true, readsOldChunks := true, prefersKeepAlive := true
  countsEmptyCoding := true, closesLoosely := true
  takesProxyConnection := true, closesBehindHead := true, endsBehindInterim := true, forgetsVersion := true
  forgetsClose := true, endsWhenIdle := true, alwaysTunnels := true, needsUpgrade := true }

/-- What a request of an agent that keeps connections says of its connection. -/
def habit : Habit := { alwaysSaysKeepAlive := true }

/-! ## HTTP/2 -/

/-- What nghttp2 does where RFC 9113 lets it choose. -/
def choices : Http2.Choices := { takesPushes := true, checksPadding := false, mostReserved := 200 }

/-- Where it, or Node behind it, does not go by the text. -/
def departures2 : Http2.Departures := {
  ignoresPriorities := true, dropsBehindEnd := true, endsForOrder := true, endsForWindows := true, endsForSizes := true
  endsForNoPadding := true, takesAnyPromise := true, takesAnyPath := true, endsForPongs := true, endsForLength := true
  endsWithPeer := true, checksLast := true, takesResetForEnd := true, keepsCodes := true, dropsBadFields := true
  takesTe := true, checksLengths := true }

end Net.Node
