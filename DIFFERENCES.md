# Differences from the references

Every intended difference between slean-typescript's semantics and its references (ECMA-262 with the pinned profile, the pinned WHATWG standards, the pinned Node release) is listed here, in the commit that makes it, with vjeux's approval (spec 002 FR1).

**vjeux's rule for the literal text against what is live.** vjeux, Dec 28 2026, 08:49 Paris, approving the first corrections: "Thanks! Let's build what is live for these cases instead of the literal spec. Keep it in differences.md". Where the literal text of a reference and what V8, SpiderMonkey and JavaScriptCore all do disagree, checked by running all three, the semantics does what they do, and the difference is listed here with these words as its approval and the runs that show it. Where the engines disagree with each other, or test262 asserts the literal text, vjeux decides first. Reporting a difference upstream needs his word for that report.

Each entry gives: the reference and the clause or API, what the reference does, what slean-typescript does, why, the approval, and the tests that pin the difference.

None yet.
