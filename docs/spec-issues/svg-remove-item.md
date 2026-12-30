# `removeItem` leaves the attribute as it was

**Section**: SVG 2 (Candidate Recommendation Snapshot of October 6 2026) §4.5.4 List interfaces, `removeItem(index)`.

**What the text says.** `clear`, `initialize`, `insertItemBefore`, `replaceItem` and `appendItem` all have the step “If the list reflects an attribute, or represents the base value of an object that reflects an attribute, then reserialize the reflected attribute.” The steps of `removeItem` detach the item, remove it and return it.

**The problem.** After `removeItem` the list has other items than its attribute says, and the next time that the attribute is changed or the list is synchronized the item is back.

**A program.** On a page with `<svg><polyline points="1,2 3,4 5,6"/><text x="1 2 3"/><g transform="translate(10 20) scale(2)"/></svg>`:

```js
const line = document.querySelector("polyline"), text = document.querySelector("text"), group = document.querySelector("g");
line.points.removeItem(1); text.x.baseVal.removeItem(0); group.transform.baseVal.removeItem(0);
console.log(line.getAttribute("points")); console.log(text.getAttribute("x")); console.log(group.getAttribute("transform"));
```

**What browsers do.** Both change all three attributes. Chromium 159.0.8154.112 logs `1 2 5 6`, `2 3` and `scale(2 2)`, and Firefox 162.0.2 `1,2 5,6`, `2 3` and `scale(2)`: how the numbers are written is another question. They were run on Dec 30 2026.

**What the transcription does.** The generated steps of `removeItem` have the step of the other methods in front of the last one (`spec-data/svg2/20261006/corrections.txt`, `svg-remove-item`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported in 2018 and open: [w3c/svgwg#461](https://github.com/w3c/svgwg/issues/461), with the same change in [#1308](https://github.com/w3c/svgwg/pull/1308) of Dec 26 2026. The newest draft has the same steps (read on Dec 30 2026).
