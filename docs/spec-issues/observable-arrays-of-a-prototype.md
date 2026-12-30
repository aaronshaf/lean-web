# An observable array is made for the prototype, and looked for on each object

**Clause**: Web IDL (Review Draft of September 2026) §3.7.6 Attributes, the attributes of an interface, step 1.8; §3.2.28 Observable arrays.

**What the text says.** > 8. If _attr_'s type is an observable array type with type argument _T_, then set _target_'s backing observable array exotic object for _attr_ to the result of creating an observable array exotic object in _realm_, given _T_, _attr_'s set an indexed value algorithm, and _attr_'s delete an indexed value algorithm.

The attribute getter returns “_jsValue_'s backing observable array exotic object for _attribute_”, where _jsValue_ is the object that it is called on, and §3.2.28 says that “JavaScript objects that represent platform objects have a backing observable array exotic object for each regular attribute of an observable array type”.

**The problem.** The attributes of an interface without [`Global`] are defined on its interface prototype object, so _target_ is that. The prototype gets the array, once, and the object that the getter asks has none.

**What engines do.** Each document and each shadow root has an array of its own: `document.adoptedStyleSheets !== document.implementation.createHTMLDocument().adoptedStyleSheets` is *true* in the three browsers.

**What the transcription does.** The step does nothing, and an object gets its arrays when it is made: `MakeAnObjectThatImplements` (`spec-data/webidl/2026-09/corrections.txt`, `observable-arrays-of-a-prototype`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
