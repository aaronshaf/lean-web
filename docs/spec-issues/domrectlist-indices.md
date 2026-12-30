# Nobody says which indices a list of rectangles has

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025) §4 The `DOMRectList` interface.

**What the text says.** The interface has an indexed property getter, `getter DOMRect? item(unsigned long index)`, and the text says what `length` and `item()` return.

**The problem.** Web IDL asks for more: an interface with such a getter “must define what the supported property indices are at any given time” (§2.5.6.1). Without them the list has none, and `list[0]` is *undefined*. DOM says it for each of its own lists: “The object's supported property indices are the numbers in the range zero to one less than the number of nodes represented by the collection.”

**A program.** On any page:

```js
const list = document.documentElement.getClientRects();
console.log(list[0] instanceof DOMRect, 0 in list, 1 in list, Object.keys(list));
```

**What browsers do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `true true false` and a list with `0`. They were run on Dec 30 2026.

**What the transcription does.** The supported property indices are the numbers from zero to one less than the number of rectangles (`spec-data/geometry/20251204/definitions.notation`). No step of the text changes, for it has none there. [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The draft says nothing about it either (read on Dec 30 2026). We found no issue about it.
