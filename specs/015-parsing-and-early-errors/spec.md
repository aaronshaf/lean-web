**ID**: `015-parsing-and-early-errors` · **Created**: 2026-12-28 · **Status**: Draft · **Decider**: vjeux · **Owner**: parser · **Builds on**: spec 010, spec 011

# Parsing and early errors

> The key words **MUST**, **MUST NOT**, **SHOULD**, **SHOULD NOT** and **MAY** are to be interpreted as described in RFC 2119 and RFC 8174 when, and only when, they appear in capitals.

## Intent

The semantics takes source text (spec 001 FR8), so parsing is part of it: a program means what the ECMA-262 grammar says its text means, not what a front end's parser thinks. This spec is the Lean parser over the transcribed grammar (spec 010), the static semantics and early errors that decide whether a program runs at all, and the way a fast external parser can help without being trusted.

## Terms

- **Parse Node**: the spec's parse tree node (§5.1.4), with its production and its children.
- **Cover grammar**: a production parsed one way and reparsed as another (§5.1.4: `CoverParenthesizedExpressionAndArrowParameterList`, `CoverCallExpressionAndAsyncArrowHead`, object literals as assignment patterns).
- **Parse certificate**: a Parse Node tree given with the source, which Lean checks derives the source (FR6).

## Requirements

- **FR1 — Grammar from the transcription.** The parser MUST read the lexical and syntactic grammars from the generated data (spec 010 FR4), including parameters (`[Yield]`, `[Await]`, `[In]`, `[Return]`, `[Tagged]`, `[UnicodeMode]`, `[N]`), lookahead restrictions, `[no LineTerminator here]`, the goal symbols (InputElementDiv, InputElementRegExp, InputElementTemplateTail, …) and Annex B's grammar extensions in the web and Node profiles.
- **FR2 — Soundness theorem.** `theorem Parse.sound` MUST state that every Parse Node the parser returns derives exactly the input under the grammar, with the right goal symbols at each token, and that its static semantics' early errors were checked.
- **FR3 — Completeness and unambiguity.** `theorem Parse.complete` MUST state that if the input has a derivation that the spec's disambiguation rules select, the parser returns it; together with FR2 the parser is a function of the spec's grammar. Where full completeness is not yet proved, the gap MUST be stated as a hypothesis of the theorems that need it (spec 005 FR4), and tested (FR7).
- **FR4 — Automatic semicolon insertion and cover grammars.** ASI (§12.10) and every cover grammar MUST be handled as the spec states, by the grammar data and one ASI procedure, not by special cases per construct.
- **FR5 — Early errors.** Every early error rule (static semantics `Early Errors` sections, including Annex B's changes) MUST be applied from the transcription; a program with an early error MUST produce the error the spec names at the phase it names (parse or resolution), which test262's negative tests check.
- **FR6 — Parse certificates.** The front end (spec 040) MAY send, with each module's source, a Parse Node tree produced by a fast external parser. Lean MUST check that the tree derives the source and passes the early error rules before using it (`theorem Parse.check_sound`); a tree that fails the check MUST be ignored and the source parsed by the Lean parser. A certificate never changes a result, only time.
- **FR7 — Testing against engines.** Beyond test262's syntax tests, `cargo xtask differential node --parse` MUST compare acceptance and rejection (and the error kind) between the Lean parser, with each engine's profile, and V8, SpiderMonkey and JavaScriptCore on generated programs, including ASI corner cases, regular expression literals, template literals, unicode escapes in identifiers and keywords, and every cover grammar. A difference that a program in `tests/profiles/` shows already is counted and not found again.
- **FR8 — Positions.** Every Parse Node MUST carry its source range in code units, so traces and errors map back to the source and, through source maps (spec 040 FR8), to the TypeScript.
- **FR9 — JSON and the RegExp grammar.** `JSON.parse` (§25.5.2) and the RegExp pattern grammar (§22.2.1) MUST be parsed from their standards' grammars by the same machinery, not by separate hand-written parsers. JSON's is that of ECMA-404, whose source `gen` reads (`spec.html` of the third edition); the white space that one sentence there adds to every production is added in Lean, with the sentence beside it.

## Verification plan

| Req | Verification | Level |
|---|---|---|
| FR1 | `suite test262/language` (all syntax tests); `theorem hashbang_cases`, `theorem goal_symbol_cases`, `theorem number_cases`, `theorem goals_agree`, `theorem goals_known`; with Annex B `theorem html_like_comment_cases`, `theorem if_function_cases`, `theorem for_in_initializer_cases` | conformance, unit |
| FR2 | `theorem Parse.sound`, `theorem Parse.refuses`, both about ES2026's parser by `theorem ok`; `TODO theorem Parse.earlyErrors_checked` | proof |
| FR3 | `theorem Parse.complete`; `TODO xtask differential node --parse` | proof, differential |
| FR4 | `suite test262/language/asi`; `theorem semicolon_cases`, `theorem asi_cases`, `theorem semicolons_never_inserted`, `theorem cover_grammar_cases`, `theorem cover_grammar_errors`, `theorem block_cases`, `theorem if_function_block`; `theorem Parse.nodes_sound`, `theorem Parse.nodes_refused`, both about ES2026's parser by `theorem roles_ok` | conformance, unit, proof |
| FR5 | `suite test262` negative tests (phase parse and resolution); `theorem strict_mode_cases` | conformance, unit |
| FR6 | `TODO theorem Parse.check_sound`; `TODO bad_certificate_ignored` | proof, unit |
| FR7 | `xtask differential node --parse` (the cycle tries new texts), `every_nonterminal_comes_up`, `covers_are_read`, `texts_depend_on_the_seed_only`, `changes_depend_on_the_seed_only`, `a_text_is_its_tokens`, `texts_are_made_small`, `shapes_leave_names_out`, `known_programs_are_found_again`, `only_programs_are_taken`, `theorem parse_cases` | differential, unit |
| FR8 | `theorem Parse.ranged`, `theorem Parse.texts`, both about ES2026's parser by `theorem ok` and `theorem roles_ok`; `theorem range_cases` | proof, unit |
| FR9 | `suite test262/built-ins/JSON/parse`, `suite test262/built-ins/RegExp` (syntax); `xtask differential node` (its programs parse texts that may be JSON); `json_productions_are_read`, `theorem EcmaParse.Json.isMatchedBy_spec`, `theorem white_space_cases`, `theorem json_texts`, `theorem not_json_texts`; `theorem numeric_string_cases`, `theorem pattern_cases`, `theorem order_cases`, `theorem pattern_order_cases`, `theorem pattern_group_cases`; `theorem PatternParser.sound`, `theorem PatternParser.refuses`, both about ES2026's parser by `theorem edition_ok` | conformance, unit, proof |

## Decision log

### DEC-1 — The semantics owns parsing; external parsers only send certificates

A fast Rust parser (oxc or similar) would be quicker to build, but its parse would then be trusted for every program. Owning parsing in Lean keeps the trusted base fixed (spec 005 FR1); certificates recover most of the speed, since checking a tree is linear while finding one is not. ecma-formal parses in Lean with a checked kernel and a memoized search, which shows the approach works on the full grammar. Accepted by vjeux, Dec 28 2026.
