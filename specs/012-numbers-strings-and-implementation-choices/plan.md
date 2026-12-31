# Plan: numbers, strings and implementation choices (M1)

Lane: numerics (built by the machine agent). Order of work; each task names the requirements it serves and the test that shows it.

1. **Exact binary64** (FR1, FR2): `EcmaEngine.Binary64`, its rational value, and rounding. Shown by `theorem Binary64.round_correct`, which states §6.1.6.1's definition of "the Number value for x" word for word, and `binary64_edge_cases`.
2. **The operations of §6.1.6.1** (FR1, FR2): each by its spec algorithm over exact values. Shown by their laws in `theorem EcmaEngine.laws` and by comparison with Node (task 6).
3. **`Number::toString` and `StringToNumber`** (FR4): the shortest digits, nearest to the exact value; numeric literals, exactly rounded. Shown by theorems on the digits and by task 6.
4. **Strings and BigInts** (FR5, FR7): strings are code units packed in pieces of 256 (`EcmaEngine.Text`), BigInts are Lean integers. Shown by the laws.
5. **The store and the model** (spec 011 FR3): `EcmaEngine.model`. Shown by `theorem EcmaEngine.laws`.
6. **Comparison with Node** (FR10, for what M1 has): a Rust tool generates edge cases and random inputs, runs them in Node and in a compiled Lean program, and compares. Shown by its own run, through `cargo xtask`.
7. **Profiles and open points** (FR8, FR9): `EcmaEngine.Profile` and `docs/open-points.md`. Shown by review.

## Decisions

- **One representation per value.** A finite Number is a sign, a significand and an exponent in the canonical form of IEEE 754 (the significand has 53 bits unless the exponent is the smallest), with the proof inside, so equal Numbers are equal Lean values and the kernel compares them as numbers.
- **Lean's own `Float` is not used in M1.** Since Lean 4.37 its arithmetic has a logical model (`Float.Model`), so compiled code can get hardware speed by a proof that the exact operation equals the model's, instead of an override that is only tested. That is the intended way to serve FR3, after M1. `docs/compiled-overrides.md` starts empty.
- **Everything reduces in the kernel** (spec 011 FR14): natural numbers and integers, structural recursion, no `UInt64`, no `Float`.

## M2

8. **Bytes of Numbers** (FR1, FR8): `Ecma/Format.lean` has the three formats of IEEE 754 that typed arrays store, as one definition with two parameters. Shown by `floats_as_bytes` and `bytes_as_floats`; compared with Node on random bits.
9. **Text** (FR4, FR5, FR6): digits for `toFixed` and its companions, white space, case, normal forms and properties. `cargo xtask gen` writes the tables from the Unicode Character Database. Shown by `EcmaEngine.TextTest`, `EcmaEngine.PatternTest`, and by Unicode's own `NormalizationTest.txt` (20,171 lines, none wrong; run by hand on Dec 28 2026).
10. **Dates** (FR8): the calendar with whole numbers, proved to find the year of every day (`Calendar.yearOfDay_spec`); the standard's format; V8's reading of others, compared with Node on 1,300,000 random texts.
11. **`Math`** (FR1, FR8): square roots exactly, with a proof; V8's other functions as ports of its code over exact arithmetic, compared with Node on 69,000 arguments, to the last bit.

### Decisions

- **A table is packed.** A leaf of a table holds 16 entries in one natural number, 21 bits for each code point: the kernel builds a table of 5,982 entries in 0.7 s and 2 MB instead of 9.6 s and 25 MB.
- **The ports of fdlibm keep Sun's and V8's notices** in the file, as their licenses ask.
- **`Math.pow` is not V8's code** but the platform's C library. The model answers as Node does on Linux: glibc's algorithm is Arm's, which has a license that allows a port, and with the operations that the compiler fuses on a processor that can, the results are Node's to the last bit (`EcmaEngine/V8/Libm.lean`). On macOS and Windows they can differ in the last place.
- **A profile that does not know an answer says so** (`MathFunctions.unknown`, `OtherDates.unknown`), and the run stops with the name of the function.
- **The text of a built-in function is the profile's** (`EcmaEngine.NativeTexts`), by the algorithm of the function, as the engines' answers for callers are (`EcmaEngine.Callers`). The standard asks for two things that can not both hold for `RegExp`'s `$&`, so `test262` and `strict-spec` have the syntax, and the profiles of the engines the name ([the page](../../docs/spec-issues/text-of-an-odd-name.md)). Every function that can be reached from the global object was compared with each engine on Dec 31 2026.

## Not yet

Hardware arithmetic in compiled code (FR3), time zones other than UTC and their database (FR8), and what `docs/open-points.md` lists as unsupported.
