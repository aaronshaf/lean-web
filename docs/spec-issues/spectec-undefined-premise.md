# A premise that is undefined, in SpecTec

**Clause**: SpecTec, the notation that the core specification of WebAssembly is written in, at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)): `spectec/src/il/eval.ml`, `reduce_exp_call`; `spectec/doc/semantics/il/5-reduction.spectec`, the rules `Step_exp/MATCH-ctx-fail2`, `Step_clause/CLAUSE-ctx-fail4` and `Step_prems/IF-ctx-fail`; `spectec/doc/Language.md`, “Pattern Matching”.

**What the text says.** A function is defined by clauses, each with a pattern and with premises. The manual says which one applies:

> When a definition, such as a function or type, is given by multiple clauses, then the patterns of each clause are tried in order, until one is found that matches *and* whose premises hold.

A premise can be true or false. It can also be undefined, when something in it is: a place that a sequence does not have, 2 to the power of a negative number, a call of a function that has no result. The two official definitions of what SpecTec means do not do the same then.

The tool's evaluator goes on to the next clause, as it does for a premise that is false (`Error _`):

```ocaml
match reduce_prems env s prems with
| Ok (Some s') -> Ok (Some (Subst.subst_exp s' e))
| Error _ -> reduce_exp_call static env id args clauses' at
```

The formal semantics lets the whole call be undefined (`eps`): a premise with an undefined expression fails, a clause with such a premise fails, and a call with such a clause fails.

```
rule Step_prems/IF-ctx-fail:
  S |- IF e ~>_{} eps
  -- Step_exp: S |- e ~> eps

rule Step_clause/CLAUSE-ctx-fail4:
  S |- CLAUSE `{q*} a* `=> e `- pr* ~> eps
  -- Step_prems: S |- pr* ~>_s eps

rule Step_exp/MATCH-ctx-fail2:
  S |- MATCH a* WITH clause* ~> eps
  -- Step_clause: S |- clause*[n] ~> eps
```

**The problem.** The two give different results where a premise is undefined and a later clause applies. The manual's sentence does not name the case; read literally it is for the evaluator, since a premise that is undefined does not hold.

**A program.** In the notation itself, since no WebAssembly module gets there:

```
def $sat_s_(N, int) : int
def $sat_s_(N, i) = $(-2^(N-1))     -- if i < $(-2^(N-1))
def $sat_s_(N, i) = $(2^(N-1) - 1)  -- if i > $(2^(N-1) - 1)
def $sat_s_(N, i) = i               -- otherwise
```

For N = 0, 2^(N-1) has no value. By the evaluator `$sat_s_(0, 5)` is 5, by the formal semantics it is undefined.

**What the transcription does.** The generated functions go on to the next clause, as the evaluator does (spec 016 DEC-7). It changes nothing that a module can observe. 25 functions have a premise that can be undefined before another clause, all in the numerics; the source has the clauses of eight, and the document those of the others. Nine are about integers. Four of them, `$signed_`, `$inv_signed_`, `$idiv_` and `$irelaxed_swizzle_lane_`, are the same with either reading. The other five, `$sat_s_`, `$iabs_`, `$imin_`, `$imax_` and `$irelaxed_q15mulr_`, differ only at the width 0, and the source calls them only on lanes, which have 8 bits or more, and in sums that are undefined at the width 0 anyway. The other 16 are about floating-point numbers, where an infinity and a NaN have no value; they have clauses of their own before. 13 are the same with either reading for every number, `$trunc__` and `$relaxed_trunc__` for every width of integers but 0, and `$fround_` for the two widths that floating-point numbers have. `subprojects/wasm/lean/Wasm/Undefined.lean` proves each of these, and stops the build when a new version of the source adds a function to the 25.

**What engines do.** Nothing here reaches them.

**Known elsewhere.** On Dec 28 2026 both files are the same on the repository's main branch, and a search of its issues and pull requests by keyword found nothing about it. The three rules came with [3db6d663](https://github.com/WebAssembly/spec/commit/3db6d663b7dc2258818c2eed7e713a0ea2b42bf7), “Model failure in IL semantics”, on Apr 29 2026, and what the evaluator does with [65db2fb1](https://github.com/WebAssembly/spec/commit/65db2fb16f88790346499ebf986f2c54b992929b), “Overhaul handling of partiality in evaluator (WIP)”, on Jun 2 2026. Neither message says anything of the difference. It has not been reported.
