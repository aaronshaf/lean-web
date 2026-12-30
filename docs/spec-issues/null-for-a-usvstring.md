# `[LegacyNullToEmptyString]` does nothing for a `USVString`

**Clause**: Web IDL (Review Draft of September 2026) §3.2.12 USVString, step 1; §3.4.6 [`LegacyNullToEmptyString`].

**What the text says.** §3.4.6 has the extended attribute for both types: “If the [`LegacyNullToEmptyString`] extended attribute appears on the `DOMString` or `USVString` type, it creates a new IDL type such that that when a JavaScript null is converted to the IDL type, it will be handled differently from its default handling. Instead of being stringified to *"null"*, which is the default, it will be converted to the empty string.” The steps for a `USVString` begin with

> 1. Let _string_ be the result of converting _V_ to a `DOMString`.

**The problem.** What null becomes is decided by the steps for a `DOMString`, which ask whether “the conversion is to an IDL type associated with” the extended attribute. Step 1 converts to a `DOMString` without any, so null becomes *"null"* and the attribute has no effect.

**What engines do.** No text that is pinned here has the attribute on a `USVString`, so no page can tell.

**What the transcription does.** Step 1 converts to a `DOMString` with the extended attributes of the type that is asked for (`spec-data/webidl/2026-09/corrections.txt`, `null-for-a-usvstring`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
