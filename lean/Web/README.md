# Web

The web platform. `Gen/` has the algorithms of the standards, generated from their transcriptions; the rest is the host of a page, which they run on. Spec [020](../../specs/020-web-platform/spec.md), and its [plan](../../specs/020-web-platform/plan.md) with the list of host operations.

## Use it from Lean

**No page runs yet.** The web platform is being generated from its standards, and the first of them come next. What works today is bringing a domain into ASCII, as URLs do:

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

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `cargo xtask build Web`. `cargo xtask coverage` says how much of each web standard is written.
