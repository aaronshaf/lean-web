# A backslash in front of `c` in a class, with the flag `u`

**Clause**: ES2026 §B.1.2 Regular Expressions Patterns, the production of |ClassAtomNoDash|.

**What the text says.** Annex B lets a backslash in front of `c` stand for itself in a class, when no letter follows that would make it a control character:

> ClassAtomNoDash[UnicodeMode, NamedCaptureGroups] ::
> - SourceCharacter but not one of `\` or `]` or `-`
> - `\` ClassEscape[?UnicodeMode, ?NamedCaptureGroups]
> - `\` [lookahead = `c`]

**The problem.** The last alternative has no `[~UnicodeMode]`, so it is there with the flags `u` and `v` as well. The clause says that none of its additions “change the syntax of Unicode patterns recognized when parsing with the [UnicodeMode] parameter present on the goal symbol”, and this one does: §22.2.1 has no such alternative, so `[\c]` is no pattern there. The same alternative of |ExtendedAtom| can only be reached without the flag.

**A program.**

```js
/[\c]/u
```

By the grammar of the annex this is a pattern that matches a backslash or a `c`.

**What the transcription does.** The transcription has the production as it is. The generated grammar has `[~UnicodeMode]` in front of the last alternative (`corrections.txt`, `backslash-c-in-a-class`), which [DIFFERENCES.md](../../DIFFERENCES.md) lists.

**What engines do.** All three throw a *SyntaxError* for `[\c]`, `[\c*]`, `[\c0]` and `[a\c]` with `u` and with `v`, and accept them without: Node 26.15.1 (V8 14.6), SpiderMonkey 164.0a1 and JavaScriptCore 331672@main were run. test262 asks for the *SyntaxError* in `built-ins/RegExp/unicode_restricted_identity_escape_c.js` and `unicode_restricted_identity_escape_alpha.js`.

**Known elsewhere.** Not reported upstream, as far as we found: we searched the issues and pull requests of tc39/ecma262 on Dec 28 2026. The draft of Dec 23 2026 has the same production. The pull request [#2445](https://github.com/tc39/ecma262/pull/2445), which removes other ambiguities from this grammar, assumes that the annex changes nothing with the flag.
