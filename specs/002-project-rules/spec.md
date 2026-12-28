**ID**: `002-project-rules` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: coordinator · **Builds on**: spec 001

# Project rules

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The rules every contributor follows, human or agent, recorded as a spec so they have one home. [AGENTS.md](../../AGENTS.md) summarizes them for day-to-day work. They are slean's rules, adapted to a project whose product is a semantics and its proofs (DEC-1).

**Rule #1 is correctness (FR1).** Every other rule, every speed goal and every milestone yields to it.

## Requirements

- **FR1 — Correctness above all.** *(review)* A change that makes the semantics answer differently from its reference (ECMA-262 with the pinned profile, the WHATWG standards, the pinned Node release) MUST NOT land, unless the difference is approved by vjeux and listed in [DIFFERENCES.md](../../DIFFERENCES.md) in the same commit. A wrong answer is never traded for speed or coverage. A difference that follows each engine profile's live engine, checked by running it, with the test262 profile doing what test262 asserts, is approved by vjeux's rule of Dec 28 2026 quoted at the top of DIFFERENCES.md; any other difference needs his word for that case.
- **FR2 — Lean for the semantics, Rust for tools.** *(review)* The semantics, layers, checker and proofs MUST be Lean. Every tool outside them MUST be Rust and run through `cargo xtask`. There MUST NOT be shell or Python script files; a shell line in documentation types one command.
- **FR3 — Every speed-up lands with its proof.** *(review)* A faster layer, data structure, shortcut or reduction MUST land with a Lean theorem that it gives the same observations as what it replaces, for every input it accepts, and the commit message MUST name the theorem. What cannot be proved stays out, however fast it is. A heuristic that only chooses between ways that are each proved right needs numbers, not a proof.
- **FR4 — No dual paths, no dead code.** *(review)* A new path replaces the old one in the same change that turns it on, everywhere; there MUST NOT be a switch that keeps both. L0 is the exception by design (spec 001 FR1): it is the reference, not an alternative path. Versions of an upstream kept side by side (spec 003 FR12) are not dual paths either: each is its own reference. Parked experiments, unused options and permanent A/B toggles MUST be deleted.
- **FR5 — Fix the shared piece.** *(review)* When a shared definition, lemma, data structure or tool is slow or wrong, it MUST be fixed in place so every user benefits. A parallel "fast" twin or a local workaround MUST NOT be added.
- **FR6 — One answer to each question.** *(review)* An algorithm MUST be written once; a question asked in several places (where is this module, is this the same state, what is this object's shape) MUST be answered by one function that the others call.
- **FR7 — Every bug is a sweep.** A commit that fixes a bug MUST carry a `Sweep:` line naming the sibling places audited and what was fixed, or that none exist, and MUST add a test cited from a spec. `cargo xtask pre-push` refuses a fix without it.
- **FR8 — Contact outside needs approval.** *(review)* No issue, pull request, comment or message to any other project or person MAY be made without vjeux's explicit approval of that item.
- **FR9 — Nothing internal in the repository.** *(review)* The repository MUST NOT contain secrets, hostnames, internal links, internal tool names or personal paths, in files or commit messages. `cargo xtask pre-push` checks added lines against a list kept outside the repository (spec 003 FR9).
- **FR10 — Checks before landing take under five minutes.** Everything a landing waits for MUST finish in under five minutes of wall time, all together, for every change. Full suites run on `main` all the time (spec 004 FR10); what they find is reverted at once and repaired beside.
- **FR11 — Read by someone else.** *(review)* A change MUST NOT land before another contributor has read it. The commit MUST say who read it, what ran on exactly that commit, and what did not: every commit that lands has the line `Read-by: <lane>`, and the last one of a hand-off `Ran: …` and `Not-run: …` too. The landing check refuses commits made from Dec 29 2026 on that lack them.
- **FR12 — Claims need evidence.** *(review)* A conformance claim MUST name the suite, its version set and the counts. A speed claim MUST give before and after numbers from the same machine, end to end, with the losing cases shown.
- **FR13 — Nothing silently dropped.** A run, a check or a build that could not do part of its work MUST say so and MUST NOT report success: a skipped test counts as not passed, a skipped action makes a model check fail unless the harness allows it by name (spec 041 FR9), a timeout is its own status.
- **FR14 — Specs first.** *(review)* Work MUST start from the spec that covers it. A contributor who finds no spec, or a spec that is wrong, MUST ask vjeux in one line before widening scope. Decisions MUST be recorded as [specs/README.md](../README.md) says.
- **FR15 — Small commits, one concern each.** *(review)* Commits MUST be small and frequent, rebased on the latest `main`, each about one concern, with a message that names the spec requirements it touches (`spec 013 FR4`).
- **FR16 — Proof hygiene.** Proofs MUST use only `propext`, `Quot.sound` and `Classical.choice`; `sorry`, `native_decide`, `axiom` declarations and `implemented_by` on anything a theorem depends on MUST NOT appear (spec 005 FR2). Assumptions are hypotheses of the theorems that use them (spec 005 FR4).

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `review: DIFFERENCES.md entry with vjeux's approval for every intended difference`; `xtask profiles` (each engine profile does what its engine does); `the_page_has_every_known_difference`; conformance gates of spec 004 | review, conformance |
| FR2 | `xtask pre-push` (refuses `*.sh`, `*.py` and shebang scripts); `scripts_are_refused` | integration, unit |
| FR3 | `review: the commit names the theorem`; `xtask axioms` | review, proof |
| FR4 | `review: no feature flag keeps two paths` | review |
| FR5 | `review` | review |
| FR6 | `review` | review |
| FR7 | `xtask pre-push` (refuses a fix without `Sweep:` and without a test citing a spec); `fixes_need_a_sweep_and_a_test` | integration, unit |
| FR8 | `review` | review |
| FR9 | `xtask public-check` | integration |
| FR10 | `xtask full-check --landing` prints its wall time and fails past 5 minutes; `steps_fail_late_and_together`, `processes_below_are_found`, `the_module_of_a_process_is_named` | integration, unit |
| FR11 | `xtask full-check --landing` (each commit says who read it), `what_lands_was_read`; `review` | integration, unit, review |
| FR12 | `review` | review |
| FR13 | `runner_never_passes_with_skips`, `unknown_arguments_are_refused`, `a_missing_runner_is_an_error`; `TODO checker_never_passes_with_skips` (spec 050) | unit |
| FR14 | `review` | review |
| FR15 | `review`; `commits_name_what_they_serve` | review, unit |
| FR16 | `xtask axioms` | proof |

## Decision log

### DEC-1 — slean's rules, adapted

The project follows the rules vjeux set for slean (correctness first, proofs for optimizations, no dual paths, Rust-only tooling, checks under five minutes, decisions recorded in specs), adapted where slean's are about stock Lean: here the references are ECMA-262, the WHATWG standards and Node. Accepted by vjeux, Dec 28 2026.

### DEC-2 — Wrong answers block, timeouts are tracked

A wrong answer on a conformance test is a release blocker and a bug to sweep. A timeout is not a wrong answer: it is counted and tracked as a speed problem (spec 004 FR4). This keeps speed work from hiding correctness work and the other way round. Accepted by vjeux, Dec 28 2026.
