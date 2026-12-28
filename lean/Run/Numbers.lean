import EcmaEngine.Binary64.Bits
import EcmaEngine.Model

/-!
# Numbers, one calculation per line

`lean-web-numbers` reads calculations from its input and writes one result per line, for
`crates/numbers` to compare with Node's (spec 012 FR10). A Number is the 16 hexadecimal digits of its
binary64 encoding.

```text
add 3ff0000000000000 4000000000000000     4008000000000000
lt 3ff0000000000000 4000000000000000      true
round 12345678901234567890 -5             the Number value for 12345678901234567890 × 10^-5
digits 3fb999999999999a                   0 1 1: the n, k and s of Number::toString in radix 10
```
-/

namespace Run.Numbers

open Ecma EcmaEngine Binary64

/-- The natural number hexadecimal digits spell. -/
def ofHex (s : String) : Option Nat :=
  s.toList.foldlM (init := 0) fun n c =>
    let d := c.toNat
    if 0x30 ≤ d && d ≤ 0x39 then some (16 * n + (d - 0x30))
    else if 0x61 ≤ d && d ≤ 0x66 then some (16 * n + (d - 0x57))
    else none

/-- The 16 hexadecimal digits of a Number's encoding. -/
def hex (x : Binary64) : String :=
  let digits := (Nat.toDigits 16 (toBits x))
  String.ofList (List.replicate (16 - digits.length) '0' ++ digits)

/-- The result of one calculation; `none` when the line is not one. -/
def answer (line : String) : Option String := do
  let number (s : String) : Option Binary64 := (ofHex s).map ofBits
  match line.splitOn " " with
  | ["add", a, b] => return hex (add (← number a) (← number b))
  | ["sub", a, b] => return hex (add (← number a) (neg (← number b)))
  | ["mul", a, b] => return hex (mul (← number a) (← number b))
  | ["div", a, b] => return hex (div (← number a) (← number b))
  | ["lt", a, b] => return toString (lt (← number a) (← number b))
  | ["pow", a, b] =>
    match power (← number a) (← number b) with
    | some x => return hex x
    | none => return "unknown"
  | ["round", digits, exponent] =>
    return hex (ofMath (decimalValue false (← digits.toNat?) (← exponent.toInt?)))
  | ["digits", a] =>
    let (n, k, s) := Binary64.digits (← number a) 10
    return s!"{n} {k} {s}"
  | _ => none

end Run.Numbers

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readToEnd
  let out ← IO.getStdout
  for line in input.splitOn "\n" do
    if line.isEmpty then continue
    match Run.Numbers.answer line with
    | some result => out.putStrLn result
    | none =>
      IO.eprintln s!"lean-web-numbers: not a calculation: {line}"
      return 2
  return 0
