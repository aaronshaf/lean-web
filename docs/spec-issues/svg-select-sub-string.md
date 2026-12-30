# `selectSubString` can not select the last character

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §11.13.1 Interface SVGTextContentElement, `selectSubString(charnum, nchars)`, step 4.

**What the text says.**

> If _charnum_ ≥ _count_ or _end_ ≥ _count_, then throw an IndexSizeError.

_count_ is the number of characters and _end_ is _charnum_ + _nchars_.

**The problem.** _end_ is where the selection stops, so it is _count_ when the last character is selected. Read as written, no selection can have that character, and all of a text can not be selected.

**A program.** On a page with `<svg><text>abcdef</text></svg>`:

```js
const text = document.querySelector("text");
for (const [charnum, nchars] of [[0, 6], [0, 5], [5, 1], [0, 10], [6, 1]]) {
  try {
    text.selectSubString(charnum, nchars);
    console.log(getSelection().toString());
  } catch (error) {
    console.log(error.name);
  }
}
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `abcdef`, `abcde`, `f`, `abcdef` and `IndexSizeError`: only _charnum_ has to be a character, and what goes on behind the last one stops there. They were run on Dec 29 2026.

**What the transcription does.** The step throws only for _charnum_, and an _end_ beyond _count_ becomes _count_ (`spec-data/svg2/20261006/corrections.txt`, `svg-select-sub-string`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it. `getSubStringLength`, the method before it, has no such rule in the text either.

**Known elsewhere.** The newest draft has the same step (read on Dec 29 2026). We found no issue about it.
