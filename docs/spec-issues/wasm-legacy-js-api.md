# The JavaScript API of the document on legacy exceptions is an older one

**Clause**: "Legacy Exception Handling" of the WebAssembly specification at the commit of the W3C draft of Dec 11 2026 ([`c92c47aa`](https://github.com/WebAssembly/spec/tree/c92c47aa986f7e88a1bf355a17aaeeaa401f23ca)), `document/legacy/exceptions/js-api/index.bs`.

**What the text says.** An exception has no address there. It is a tag, a payload and "opaqueData", which has what JavaScript threw:

> The JavaScript exception tag is a tag address reserved by this specification to distinguish exceptions originating from JavaScript.
> For any associated store _store_, the result of tag_parameters(_store_, JavaScript exception tag) must be « ».

A caught exception that leaves WebAssembly becomes "a new `Exception` for _exntag_ and _payload_", and a `Tag` has a method `type()`.

**The problem.** The WebAssembly JavaScript Interface of the same day has the same members with other steps: an exception has an address, and the same object comes back for it; the tag of what JavaScript throws has one parameter, an `externref`; there is no `Tag.type`. The two cannot both hold for one engine. The document itself says of `type()` that it "is only expected to be implemented or shipped when both this proposal and the Type Reflection proposal are".

**A program.** A function that catches with `catch_all` and throws again with `rethrow`, called with an import that throws _e_, `new WebAssembly.Exception(tag, [7])`. By the legacy text a new `Exception` comes out, and by the published one _e_.

**What engines do.** V8 (Node 26.15.1), SpiderMonkey 162.0.2 and JavaScriptCore 331672 give _e_ itself, the legacy `catch` with `WebAssembly.JSTag` has what was thrown, and none has `Tag.prototype.type`. They were run on Dec 31 2026.

**What the transcription does.** It has the published interface for the legacy instructions as well (`spec-data/wasm-js-api/20261211/`). The marks of the legacy document's sections name the ones that take their place.

**Known elsewhere.** Not searched yet.
