# Web

The web platform. `Gen/` has the algorithms of the standards, generated from their transcriptions; the rest is the host of a page, which they run on. Spec [020](../../specs/020-web-platform/spec.md), and its [plan](../../specs/020-web-platform/plan.md) with the list of host operations.

## Use it from Lean

**No page runs yet.** The web's standards are being written one by one, each whole before the next. The Infra Standard, which all others are written with, and Web IDL are the first two; Encoding, URL, DOM and Fetch come next.

**Run an algorithm of the Infra Standard.** `gives` runs the steps that the standard has for a definition, on values that are written as the standard writes them: `.s` is a string, `.bs` a byte sequence, `.xs` a list, `.e` a value such as failure.

```lean
import Web.InfraRun

open Web.InfraTest

-- forgiving-base64 encode the bytes of "foo", and decode what has a character of another alphabet
#eval same (gives n%"ForgivingBase64Encode" [.bs [0x66, 0x6F, 0x6F]]) (.s u%"Zm9v")
-- true
#eval same (gives n%"ForgivingBase64Decode" [.s u%"Zm-_"]) (.e n%"failure")
-- true

-- strictly split "a,b,,c" on U+002C (,)
#eval same (gives n%"StrictlySplit" [.s u%"a,b,,c", .n 0x2C]) (.xs [.s u%"a", .s u%"b", .s u%"", .s u%"c"])
-- true
```

An algorithm has the name of its definition: “strictly split” is `StrictlySplit`. Its steps are in `spec-data/infra/2026-07/`, in a notation that prints the standard's own sentences back:

```
$ grep -h -A 5 'operation StrictlySplit(' spec-data/infra/2026-07/strings.notation
  operation StrictlySplit(input, delimiter)
    let position = NewPosition(input)
    let tokens = « » of "strings"
    let token = CollectASequenceOfCodePoints(NoneOf(« delimiter »), input, position)
    #append(token, tokens)
    while IsPastTheEnd(position, input) is false
```

**Prove something about it.** Lean's kernel runs the same steps:

```lean
import Web.InfraRun

open Web.InfraTest

/-- Decoding ignores ASCII whitespace. -/
example : same (gives n%"ForgivingBase64Decode" [.s u%" Zm\n9v\t"]) (.bs [0x66, 0x6F, 0x6F]) = true := by decide +kernel
```

`InfraTest.lean` and `InfraListsTest.lean` have nearly three hundred of these.

**Read an IDL fragment**, by the grammar of the Web IDL Standard, and ask which of the standard's requirements it does not satisfy:

```lean
import Web.Idl.Attributes

open Ecma Web.Idl

/-- What a fragment does not satisfy, or that it is none. -/
def broken (fragment : String) : String := match definitions (fragment.toList.map Char.toNat) with
  | .ok all => toString ((Rules.broken all).map Name.toString)
  | .error _ => "no IDL fragment"

#eval broken "[Exposed=*] interface Point { constructor(optional double x = 0); readonly attribute double x; };"
-- "[]"
#eval broken "interface Point { undefined move(DOMString? to); undefined move(long to); };"
-- "[interfacesAreExposed]"
#eval broken "interface Point"
-- "no IDL fragment"
```

`Rules.criteria` has the seventy requirements by their names. Each is a definition with the standard's sentence above it (`Idl/Rules.lean`, `Idl/Collections.lean`, `Idl/Attributes.lean`).

**Bring a domain into ASCII**, as URLs do. This one is written by hand and knows ASCII domains only; the whole operation will come from its own text:

```lean
import Web.Domains

open Web

/-- A domain in ASCII, or why there is none. -/
def ascii (domain : String) : String :=
  match Domains.toASCII false false false (domain.toList.map Char.toNat) with
  | .domain d => String.ofList (d.map Char.ofNat)
  | .failure => "no domain"
  | .unsupported => "not there yet"

#eval ascii "EXAMPLE.Com"
-- "example.com"
#eval ascii "bücher.example"
-- "not there yet"
```

**Not there yet:**

- A page: `document`, events, `fetch`, and every other object of the web.
- Of the Infra Standard, what makes a JavaScript object from a JSON text, or reads one: that runs once pages do. The Encoding and URL Standards are written, and no program runs them yet.
- A domain with letters beyond ASCII, as you can see above.

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Web`. `cargo xtask coverage` says how much of each web standard is written.
