# Two functions are created with their arguments in another order

**Clause**: Web IDL (Review Draft of September 2026) §3.10 Observable array exotic objects, steps 18 and 20.

**What the text says.** > 18. Let _preventExtensions_ be CreateBuiltinFunction(the steps from § 3.10.7 preventExtensions, « », 0, *""*, _realm_).
>
> 20. Let _set_ be CreateBuiltinFunction(the steps from § 3.10.8 set, « », 4, *""*, _realm_).

**The problem.** CreateBuiltinFunction takes a behaviour, a length, a name, a List of slots and a realm (ECMA-262 §10.3.4), as the six other functions of the same algorithm have it: “CreateBuiltinFunction(the steps from § 3.10.6 ownKeys, 1, *""*, « », _realm_)”. Read as written, the length is a List and the name a number.

**What engines do.** An attribute with an observable array type, `document.adoptedStyleSheets`, works in the three browsers: an assignment to an index and to the length has its effect. A page can not reach the handler of the proxy, whose functions these are.

**What the transcription does.** Both steps have the arguments in the order of the others (`spec-data/webidl/2026-09/corrections.txt`, `arguments-in-another-order`); [DIFFERENCES.md](../../DIFFERENCES.md) lists it.

**Known elsewhere.** The upstream issues have not been searched yet; that comes before anything is reported (spec 002 FR8).
