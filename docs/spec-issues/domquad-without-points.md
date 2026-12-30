# A quad that is made of a dictionary without some points has none there

**Section**: Geometry Interfaces Module Level 1 (Candidate Recommendation Draft of December 4 2025), “create a `DOMQuad` from the `DOMQuadInit` dictionary _other_”.

**What the text says.** Steps 1 to 4 are of this form:

> Let _point1_ be the result of invoking create a `DOMPoint` from the dictionary `p1` dictionary member of _other_, if it exists.

Step 5 makes a quad of the four points.

**The problem.** Nothing says what _point1_ is when `p1` does not exist, and `DOMQuadInit` requires none of its members. The attribute `p1` of the quad is a `DOMPoint` and can not be *null*.

**A program.**

```js
const { p1, p2 } = DOMQuad.fromQuad({ p2: { x: 3 } });
console.log(p1.x, p1.y, p1.z, p1.w, p2.x, p2.y, p2.z, p2.w);
```

**What browsers do.** Chromium 159.0.8154.112 and Firefox 162.0.2 log `0 0 0 1 3 0 0 1`: a point that is not given is the origin, as if its dictionary were empty. They were run on Dec 30 2026.

**What the transcription does.** The steps say what happens for a member that exists. The generated ones have a new `DOMPoint` where there is none (`spec-data/geometry/20251204/corrections.txt`, `domquad-without-points`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** Reported in 2019 and open: [w3c/fxtf-drafts#349](https://github.com/w3c/fxtf-drafts/issues/349), with a change of the text in [#353](https://github.com/w3c/fxtf-drafts/pull/353) that makes an absent member the same as an empty one. The newest draft has the same steps (read on Dec 30 2026).
