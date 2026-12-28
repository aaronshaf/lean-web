# Differences from the references

Every intended difference between slean-typescript's semantics and its references (ECMA-262 with the pinned profile, the pinned WHATWG standards, the pinned Node release) is listed here, in the commit that makes it, with vjeux's approval (spec 002 FR1).

**vjeux's rule for the literal text against what is live.** vjeux, Dec 28 2026, 08:49 Paris, approving the first corrections: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". With his approval of proper tail calls per profile the same morning, it reads: each engine profile (v8, spidermonkey, javascriptcore) does what its live engine does, checked by running it; the test262 profile does what test262 asserts, and follows the text where test262 is silent, apart from the corrections listed here. Where the literal text and all three engines disagree, every profile follows the engines unless test262 asserts the text. Each such difference is listed here, per profile, with these words as its approval and the engine runs that show it. A case this does not settle (an engine that varies between runs or versions), a change that would make the test262 profile fail a test262 test, and any report upstream need his word for that case.

Each entry gives: the reference and the clause or API, what the reference does, what slean-typescript does, why, the approval, and the tests that pin the difference.

None yet.
