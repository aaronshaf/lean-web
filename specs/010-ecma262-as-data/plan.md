# Plan: ECMA-262 as data (M1)

Lanes: notation, ecma-language. The edition is ES2026 (17th), the latest published one, at the tag `es2026-errata` of tc39/ecma262. Order of work; each task names the requirements it serves and the test that shows it.

1. **The notation's Lean types** (FR1, FR4, FR11) in `lean/Ecma/Notation/`: names, String literals, grammars, primitives, algorithms, syntax-directed operations, early errors, schemas, intrinsics, `Program` and `Program.link`. Shown by the kernel-checked cases of `Ecma.Notation.Test` (`link_fills`, `link_alone`, `link_refuses_double_definition`, `link_refuses_undeclared`).
2. **The textual notation** (FR1): its reference in `docs/notation.md`, its parser and printer in `crates/notation`. Shown by `notation_parses_every_construct` and `printing_then_parsing_gives_the_same_data`.
3. **The phrasebook** (FR3): the table that says, for every construct of the notation, the words the standard uses for it. Printing an algorithm is applying the table. Shown by `a_clause_goes_around` and `ambiguous_phrases_are_refused`.
4. **`notation gen --check`** (FR3, FR4): print every transcribed clause, put it in its layout, compare with `spec.html` byte for byte; print the notation, parse it back, compare the data; read the standard's text again and compare what it reads with the transcription; generate twice, compare the files. Shown by the command itself and by `check_fails_on_a_changed_step`, `a_reading_the_words_do_not_have_is_refused` and `lean_is_generated_the_same_twice`.
5. **The grammar** (FR2, FR4), first of the transcription because the parser needs all of it: every production of clauses 11 to 16, the numeric string grammar, the RegExp grammar and Annex B's.
6. **M1's slice of the algorithms** (FR2): §5.2, §6, §7, §8, §9, §10.1 to §10.3, the static and runtime semantics of §12 to §16 that the slice names, §27.2 (`Promise`), with the early errors, the schemas and the intrinsics they use.
7. **Generation** (FR4) into `lean/Ecma/Gen/Es2026/`: one module per clause of the second level, one for each table, one `Program`. Shown by `gen --check` and by `Ecma.Gen.Es2026` compiling with every table ordered (`NameMap.ordered`, checked by the kernel).
8. **`notation gen --coverage`** (FR2): every clause id of `spec.html`, and whether it is transcribed, has nothing to transcribe, or is missing.
9. **Everything outside the lists** (FR12, FR13): each table as data, checked against the steps that use it; each sentence tied to the Lean, steps, data or open point that makes it true, by a mark in its layout. Shown by `gen --check`, and by `cargo xtask coverage ECMA-262`, which counts a sentence only when a second agent has read its mark. The definitions of terms are theorems of `Ecma.Terms` where a function of the machine gives them their meaning.
10. The rest of the edition (FR2), in the order the machine and parser agents need: the built-ins that test262's harness files use, then the other clauses.

## Decisions

- **A name is its own number.** Every id is the name's bytes read in base 256 (`n%"Value"` is `0x56616C7565`), so ids do not move when something is added, are the same in every edition and standard, compare in one step in the kernel, and print without a table. An alternative of a production is named by its left-hand side and its position (`IfStatement.2`); a rule of a syntax-directed operation by the operation and its first alternative (`BoundNames@LexicalDeclaration.1`).
- **Three layers of text.** *Notation* files hold the data and nothing else. The *phrasebook* gives each construct its words. *Layout* files hold the rest of the clause as it stands in `spec.html` (headings, notes, prose) with a hole where each transcribed piece goes, and, for a step whose words are not the construct's usual ones, the name of the phrase used. So the printed clause is a function of the three, and the comparison with the standard is byte for byte.
- **What a layout may hold.** An algorithm, grammar, table or early error rule left in a layout is reported as not transcribed by `--coverage`; it can not pass as layout.
- **The phrasebook is the only place where English gets a meaning**, one entry per phrase, so an auditor reads a table instead of a parser. A phrase is a pattern in the notation and, under it, the standard's words: `$x is $y` and `$x is $y`, `#copy($x)` and `a copy of $x`. It is data of the edition, `spec-data/ecma262/<edition>/phrasebook.txt`: it quotes the standard (spec 003 FR14), and a new edition with new words changes no code (spec 003 FR13). Another standard has its own for the same notation (spec 020 FR1).
- **Reading with the phrasebook helps to transcribe, and is not trusted.** The table also works from text to notation, which gives a first draft of a clause. What counts is the notation that is committed: `gen` reads nothing else, and `--check` prints from it (DEC-2).
- **The words of a line have one reading.** Printing alone does not see a wrong transcription whose words are right: “_n_ - _k_ occurrences of _c_” was first drafted as _n_ minus the occurrences. So the categories of the phrasebook are levels of precedence, as in a grammar of operators; a phrase that ends in a place takes as much as fits; an operation in a reading has to be one that the standard declares; a line with several readings left is refused; and `--check` reads the standard's text again and compares.
- **What is not transcribed is marked in the data.** The header of an algorithm whose steps can not be read yet is transcribed with `untranscribed` for steps, and so are rules and early errors. A run that needs one stops as unsupported (spec 004 FR17); a missing rule would have been taken for a chain production.
- **What is missing is listed, and can not grow unseen.** Twice a new phrase made a step unreadable that had been transcribed, once the step that looks up the operation of `a + b`: the draft was written, the round trip still held, and only a run would have shown it. `missing.txt` lists every clause with a gap; `gen --check` compares, and `draft` refuses to write a loss.
- **Prose steps are named primitives.** `Prim` (values), `Pred` (conditions) and `Action` (steps) are closed lists in Lean; a step such as “Create a mutable binding in envRec for N and record that it is uninitialized” is one of them with its arguments.
- **Conditions are not expressions.** `*true*` is a value of the language; “x is a Number” is not a value.
- **Steps keep the standard's numbers.** `NOTE` steps stay, as steps that do nothing, and each step carries its place (`3.a.ii` is `0x030102`).
- **Host hooks.** An algorithm without steps is host-defined. A hook whose default the standard spells out (`HostMakeJobCallback`) carries those steps apart (`hostDefault`).

## Needed from other lanes

- **tooling**: `spec.html` of the edition at `external/ecma262/es2026/` with the three Unicode property tables it includes, and `cargo xtask gen` running the `notation` program.
- **machine**: the primitives of `Ecma.Notation.Prim`.

## Not in M1

Annex B other than its grammar; the clauses outside the slice, except as task 9 reaches them (they show in `--coverage`); step coverage (FR8), which needs the machine and test262 running; `docs/spec-issues/` pages before an issue is found (FR7).
