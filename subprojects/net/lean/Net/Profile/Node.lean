import Net.Http.Http1
import Net.Http.Http2Departures

/-!
# How Node 26.15.1 speaks HTTP

Its `http` reads with llhttp 9.5.0, and its `http2` with nghttp2 1.71.0. This is for the comparison with it alone, `cargo xtask
differential net/http1` and `net/http2`: with these values every difference that nobody knows yet shows. Nothing else goes
through it, also not our Node: that does what the texts say, and `DIFFERENCES.md` says where the pinned one does not (DEC-15).
-/

namespace Net.Node

open Net.Http1

/-- What llhttp does where RFC 9112 lets it choose, when it is not told to be lenient. -/
def reader : Reader := {
  takesLf := false, takesAnySpace := false, isStrictLength := true, rejectsBothLengths := true
  rejectsCodingParameters := false }

/-- What it, or the client of Node behind it, does where the texts leave it open. -/
def leeway : Leeway := {
  skipsLinesBefore := true, takesOtherNames := true, refusesControls := true, mostLength := some (2 ^ 64 - 1)
  mostHead := some (16 * 1024), checksExtensions := true, mostExtensions := some (16 * 1024), mostFields := some 1000
  checksAllLengths := true, splitsConnection := true, closesLoosely := true, closesByProxyConnection := true
  closesBehindHead := true, endsWhenIdle := true, needsUpgrade := true }

/-- Where they do not go by the text. -/
def departures : Departures := {
  leeway with
  versions := some [⟨0, 9⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩]
  refusesFolds := true, refusesBadSpace := true, refusesNoCoding := true, splitsAnywhere := true, countsEmptyCoding := true
  readsOldChunks := true, prefersKeepAlive := true, takesProxyConnection := true, endsBehindInterim := true
  forgetsVersion := true, forgetsClose := true, alwaysTunnels := true }

/-- What a request of an agent that keeps connections says of its connection. -/
def habit : Habit := { alwaysSaysKeepAlive := true }

/-! ## HTTP/2 -/

/-- What nghttp2 does where RFC 9113 lets it choose. -/
def choices : Http2.Choices := { takesPushes := true, checksPadding := false, mostReserved := 200 }

/-- What it, or Node behind it, does where the texts leave it open. -/
def leeway2 : Http2.Leeway := {
  dropsBehindEnd := true, checksEveryScheme := true, endsForOrder := true, endsForWindows := true, endsForSizes := true
  endsForNoPadding := true, endsForLength := true, endsForPongs := true, endsWithPeer := true, checksLast := true
  keepsCodes := true, checksLengths := true }

/-- Where they do not go by the text. -/
def departures2 : Http2.Departures := {
  leeway2 with
  ignoresPriorities := true, takesEmptyData := true, takesResetForEnd := true, dropsBadFields := true
  takesAnyPromise := true, takesAnyPath := true, takesTe := true }

end Net.Node
