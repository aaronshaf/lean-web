import Node.Gen.Llhttp.Calls
import Node.Gen.Nghttp2.Calls

/-!
# The libraries of C, for the comparison with their C (spec 021 FR25)

`lean-web-libraries <library>` reads scripts, each up to an empty line, and does the calls in them with the Lean that is made from the library's C. After each call it says what the
function gave, which functions of others it called and with what, and every byte that has changed in what can be reached. The words of a script are in `Node.Cpp.Calls`.
-/

def main (args : List String) : IO UInt32 := do
  let libraries := [("Llhttp", Node.Gen.Llhttp.program), ("Nghttp2", Node.Gen.Nghttp2.program)]
  match args with
  | [name] => match libraries.lookup name with
    | some program =>
      Node.Cpp.Calls.run program
      return 0
    | none =>
      IO.eprintln s!"no library `{name}`: there are {", ".intercalate (libraries.map (·.1))}"
      return 2
  | _ =>
    IO.eprintln "lean-web-libraries <library>"
    return 2
