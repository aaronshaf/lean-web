# Intl

ECMA-402, the internationalization of JavaScript: `Intl` and what it changes of `toLocaleString`, `localeCompare` and the like. Spec [017](../../specs/017-ecma402-intl/spec.md), and its [plan](../../specs/017-ecma402-intl/plan.md).

`Gen/` is generated from the text of the standard, all of its steps and tables: a program that is ES2026 with ECMA-402 in it. `Gen/Later/` is the one that has Temporal as well, and what Temporal changes in ECMA-402. The text leaves to implementations what depends on a language, and says what each answer has to be like. `Laws.lean` has all of that. The answers themselves, made from Unicode's data for some seven hundred locales, are the next thing to come; until then a run stops where a step asks for one, and says which.

## Use it from Lean

**Check what you have for a locale.** The requirements for data are functions, so whoever writes a pattern or reads one from a file can ask whether it is one that the standard allows:

```lean
import Intl.LawsTest

open Intl Intl.LawsTest

-- the pattern of a list has each of its two places once, the first one first
#eval ["{0} and {1}", "{1}, {0}", "{0}, {0}"].map fun s => isTemplate (.text s)
-- [true, false, false]

-- a format for the day and the month, and the same without a value for the month
#eval isFormat (format ["day", "month"])
-- true
#eval isFormat (with' (format ["day", "month"]) "month" none)
-- false

-- units that a program can ask for
#eval ["liter", "kilometer-per-hour", "light-year"].map isUnit
-- [true, true, false]
```

**Prove that an implementation is right.** `Lawful` is everything that the text asks of one. `Intl.LawsTest` has a very small one, English alone, with the proof that it fulfils all of it, so you can begin with that. What follows from the requirements holds for each implementation that has such a proof:

```lean
import Intl.LawsTest

open Intl Intl.LawsTest

/-- Whoever sorts by it gets the same order for two strings whichever comes first. -/
example (o : CollatorOptions) (x y : List Nat) : english.compare o x y < 0 ↔ 0 < english.compare o y x :=
  (english_is_lawful.compares_consistently o x y x).2.1
```

**Read a step of the standard as data.** Each algorithm has its name in the text:

```lean
import Intl.Gen.Program

open Ecma Ecma.Notation

#eval (Gen.Es2026.AnnexB.Intl.program.algs.find? n%"CanonicalizeLocaleList").map (·.params.length)
-- some 1
```

## What is in this folder

- `Laws.lean`: what an implementation answers (`Answers`), and what the text asks of these answers (`Lawful`), each with its section.
- `LawsTest.lean`: the small implementation, and data that the requirements refuse.
- `TextTest.lean`: the constructors, prototypes, slots and Records of the generated program are as the sentences of the text say.
- `RoundingTest.lean`: the steps of rounding give the text's own table of examples.

The words of ECMA-402 are not in this repository, so what is said about a step names its section. `cargo xtask build Intl` makes the library, and brings the text from its publisher for that.
