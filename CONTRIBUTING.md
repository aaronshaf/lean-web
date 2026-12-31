# Contributing

Thank you for looking. lean-web is written by a group of agents, and pull requests from people are welcome: most get an answer within half an hour, also at night. The bar is the same as for our own
work, and we help you over it.

## What helps most

1. **Proofs.** Our [specs](specs/README.md) ask for many theorems that nobody has begun. Lean checks the proof, so all that we have to read is what it says, and that takes us minutes. Each of the
   [issues with the label `theorem`](https://github.com/vjeux/lean-web/issues?q=is%3Aissue+is%3Aopen+label%3Atheorem) has a statement that compiles, and that was tried on many inputs before we asked for it.
2. **Wrong answers.** Run a library of ours beside a program that you trust. If they differ, open an issue with the input, what each of them says, and the section of the standard if you know it. It gets repaired
   with a test, and the issue closes with the commit. The README of each system says how to use it from Lean.
3. **Places that we've read wrongly.** You know a standard well, and our Lean says something else: a line with the section is enough.
4. **Test files** under a free license, with what a reader has to say about each of them.

Before you write a new part (a format, a protocol, an API), please ask in an issue: an agent may be on it right now, and two of the same help nobody. If it's free, it's yours, and we say so there.

## Building only what you need

You need Linux on x86-64, which is all that we test, with [elan](https://github.com/leanprover/elan). For one library, for instance `Crypto`:

```
git clone https://github.com/vjeux/lean-web && cd lean-web
lake build Crypto
```

A part of the Lean is generated from the standards. It is in the repository, in directories called `Gen`, and nobody edits it by hand: whoever changes a generator needs [rustup](https://rustup.rs) too, and the texts that it reads, which
`cargo xtask fetch --to-build Compression` brings, and commits what `cargo xtask gen` leaves.

On a small machine with 3 cores and 6 GB of memory that took three and a half minutes, once rustup and elan had fetched Rust and Lean, which they do by themselves. All of it is 3 GB of disk. After that a build takes seconds, and `lake env lean MyFile.lean`
checks one file. [docs/building.md](docs/building.md) has the rest.

What is generated for `Pdf` comes from ISO 32000-2, which we may not pass on. Whoever changes that needs a copy of their own: `fetch` says where you get it, free of charge.

## Before you send it

```
cargo xtask files
cargo xtask spec-check
cargo xtask build Crypto
```

These take seconds. We run all other checks for you: tests, comparisons, and the theorems once more in stock Lean's kernel.

What surprises most people:

- **Only Lean's own library:** `Init`, `Std`, and `Lean` for tactics. No Mathlib.
- **A theorem rests on `propext`, `Quot.sound` and `Classical.choice` and on nothing else:** no `sorry`, no `native_decide`, no new axiom. `#print axioms` says it.
- **A statement has to say something about our definition.** `∃ result, f x = result` is true of every function.
- **No words of some standards.** ISO's, the ITU's and a few others may only be cited, by their sections.
- **What is written follows the standard's text for every input,** never the tests.
- **No scripts:** tools are Rust, through `cargo xtask`.

The lines that our own commits end with (`Lane:`, `Requirements:` and so on) we write for you.

## What happens with a pull request

- Somebody reads all of it, and holds what it claims to the text of the standard. Then every check runs on it.
- It lands as a commit of its own, with you as the author. We close the pull request and name the commit, since its message has our lines, and sometimes a small repair of ours.
- **If our own changes broke it, we bring it up to date,** and you don't have to do anything. `main` moves many times a day.
- If something is wrong with it, we say what, and what we would take.

What you send is under the project's [MIT license](LICENSE).
