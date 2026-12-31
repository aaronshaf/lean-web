# A text that is older than today's Web IDL has IDL that today's has no meaning for

**Clause**: Filter Effects Module Level 1 (Working Draft of Dec 18 2018), §9 and its IDL index: 28 interfaces, `SVGFilterElement` and those of the filter primitives.

**What the text says.**

```
interface SVGFEGaussianBlurElement : SVGElement {
  …
  void setStdDeviation(float stdDeviationX, float stdDeviationY);
};
```

**The problem.** Web IDL (Review Draft of September 2026) has two things to say about that, and the text was written before both:

1. “Interfaces must be annotated with an [`Exposed`] extended attribute” (§2.2), and none of the 28 is. By §3.3.7 such an interface has no exposure set, so no global object would have it.
2. There is no type `void`. The grammar takes the word for the name of a type, and no text declares one with that name; the type is called `undefined` now (§2.13.2).

**What the next version of the text has.** `[Exposed=Window]` in front of each of the 28, and `undefined setStdDeviation(…)`. web-platform-tests has them from there (`interfaces/filter-effects.idl`).

**A program.**

```js
const { set, ...own } = Object.getOwnPropertyDescriptor(self, "SVGFEGaussianBlurElement");
console.log(own.enumerable, own.value.prototype.setStdDeviation.length);
```

**What engines do.** Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 27.2 log `false 2` in a window (Dec 31 2026), and none has the name in a worker.

**What the transcription does.** `Web.Idl.ofItsTime` reads the IDL of every text with the meaning of its time: an interface without [`Exposed`] is exposed on windows, and `void` is `undefined`. It changes nothing that today's Web IDL has a meaning for (`exposure_is_kept`); an interface of today without [`Exposed`] is a mistake that `Rules.broken` names.

**Older still.** SVG 1.1, SVG Paths, DOM Parsing and some others are written in a syntax that today's grammar doesn't read: `raises (DOMException)`, `in float x`, `[Constructor]`, two interfaces to inherit from, `A implements B`. The generator writes their IDL in today's syntax for `Web.Idl` (`spec-data/<text>/idl.txt`): `in` and what is thrown fall away, `[Constructor(…)]` is a constructor operation, and the interfaces after the first one to inherit from are mixins. Where web-platform-tests keeps the IDL of the next version of the text, a member stands as that version has it, and only what the old text alone has comes from there. Of both only what has steps is declared, so that no member is there which stops a run.

**Known elsewhere.** Repaired in the next version of the text, as said above.
