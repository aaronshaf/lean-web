# Plan: numbers, strings and implementation choices (M1)

Lane: numerics (built by the machine agent). Order of work; each task names the requirements it serves and the test that shows it.

1. **Exact binary64** (FR1, FR2): `EcmaEngine.Binary64`, its rational value, and rounding. Shown by `theorem Binary64.round_correct`, which states §6.1.6.1's definition of "the Number value for x" word for word, and `binary64_edge_cases`.
2. **The operations of §6.1.6.1** (FR1, FR2): each by its spec algorithm over exact values. Shown by their laws in `theorem EcmaEngine.laws` and by comparison with Node (task 6).
3. **`Number::toString` and `StringToNumber`** (FR4): the shortest digits, nearest to the exact value; numeric literals, exactly rounded. Shown by theorems on the digits and by task 6.
4. **Strings and BigInts** (FR5, FR7): strings are packed code units (`Ecma.Utf16`), BigInts are Lean integers. Shown by the laws.
5. **The store and the model** (spec 011 FR3): `EcmaEngine.model`. Shown by `theorem EcmaEngine.laws`.
6. **Comparison with Node** (FR10, for what M1 has): a Rust tool generates edge cases and random inputs, runs them in Node and in a compiled Lean program, and compares. Shown by its own run, through `cargo xtask`.
7. **Profiles and open points** (FR8, FR9): `EcmaEngine.Profile` and `docs/open-points.md`. Shown by review.

## Decisions

- **One representation per value.** A finite Number is a sign, a significand and an exponent in the canonical form of IEEE 754 (the significand has 53 bits unless the exponent is the smallest), with the proof inside, so equal Numbers are equal Lean values and the kernel compares them as numbers.
- **Lean's own `Float` is not used in M1.** Since Lean 4.37 its arithmetic has a logical model (`Float.Model`), so compiled code can get hardware speed by a proof that the exact operation equals the model's, instead of an override that is only tested. That is the intended way to serve FR3, after M1. `docs/compiled-overrides.md` starts empty.
- **Everything reduces in the kernel** (spec 011 FR14): natural numbers and integers, structural recursion, no `UInt64`, no `Float`.

## Not in M1

Unicode tables (FR6), `Math`'s approximated functions and the other open points no slice reaches (listed in `docs/open-points.md` all the same), hardware arithmetic in compiled code (FR3), `Date` (FR8, FR10), Annex B switches beyond the profile record (FR9).
