import Protocol.Json

/-!
# Answering line by line

What a suite's runner does: it reads one JSON value from each line of its standard input, and writes the answer
to each on a line of its own, until the input ends (spec 004 FR18, spec 060 FR3). `cargo xtask conformance` keeps
one such program for each processor, and asks it thousands of cases one after the other.
-/

namespace Protocol

/-- The answer to a case that needs something that is not there yet: the suite counts it as skipped. -/
def unsupported (what : String) : Json := .obj [("unsupported", .str what)]

/-- The answer to a case that stops at a limit (spec 011 FR8): the suite counts it as a timeout. -/
def limit (which : String) : Json := .obj [("limit", .str which)]

/-- The loop of a runner that keeps something from one request to the next: `answer` says what comes back for a
request and what is kept, or what is wrong with the request. That ends the program with 2, and the reason is on its
standard error: a request that nobody understands is a mistake of whoever asks. -/
partial def serveFrom {σ : Type} (state : σ) (answer : σ → Json → Except String (IO (Json × σ))) : IO UInt32 := do
  let line ← (← IO.getStdin).getLine
  if line.isEmpty then return 0
  if line.trimAscii.isEmpty then return ← serveFrom state answer
  match Json.read line >>= answer state with
  | .error why =>
    IO.eprintln s!"cannot answer `{line.trimAscii}`: {why}"
    return 2
  | .ok answered =>
    let (result, state) ← answered
    let output ← IO.getStdout
    output.putStrLn (toString result)
    output.flush
    serveFrom state answer

/-- The `main` of a runner that answers each request by itself. -/
def serve (answer : Json → Except String (IO Json)) : IO UInt32 :=
  serveFrom () fun _ request => do
    let answered ← answer request
    return do return (← answered, ())

end Protocol
