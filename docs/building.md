# Building and checking

Everything goes through one command line, `cargo xtask` (spec 003 FR6). `cargo xtask --help` lists its commands; `cargo xtask <command> --help` says what one takes and which requirements it serves. Exit status: 0 passed, 1 found something wrong, 2 could not run.

## What a machine needs

- [rustup](https://rustup.rs) and [elan](https://github.com/leanprover/elan). They install the pinned Rust (`rust-toolchain.toml`) and Lean (`lean-toolchain`) the first time they are used.
- `git`, `curl` and `tar`, to fetch the upstream inputs.
- A C linker named `cc`, for Rust. Lean brings its own.

## From a clone to a green check

```
git clone https://github.com/vjeux/slean-typescript && cd slean-typescript
cargo xtask fetch
cargo xtask full-check --landing
```

`fetch` brings the inputs that some command reads into `external/`, each checked against its hash in `external.toml`. `full-check --landing` runs what the changed files ask for in `xtask/landing.toml`, and everything in it when nothing changed since `origin/main`.

## While working

- `cargo xtask build [<target>]` writes the generated Lean, then builds the libraries and refuses warnings, `sorry` among them; `--allow-warnings` accepts them for now.
- `cargo xtask gen` only writes the generated Lean. It is in `Gen/` directories, which git ignores, so `lake build` by itself works only after it, and after it again when a generator, its data or the branch has changed.
- `cargo xtask spec-check` checks the specs and every citation of them; `--coverage` says how each requirement's verification stands.
- `cargo xtask axioms` says what every theorem rests on, and `cargo xtask replay` has the kernel check every module again.
- `cargo xtask conformance test262 language/statements/if` runs a slice of test262, or one file of it. Every run's result is in `target/conformance/`.
- `tests/expectations/test262/latest.txt` lists the slices that run and every run in them that does not pass; anything else that does not pass fails a landing, and so does a line that is no longer true. `--update` writes it from a run. A commit that adds lines says why, after `Expectations:`.
- `cargo xtask pre-push` is everything fast, before a branch is handed over. It ends with `public-check`, which needs a list of private words that is not in the repository; `--no-public-check` leaves that to whoever pushes.
