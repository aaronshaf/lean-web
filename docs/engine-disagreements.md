# Where the engines disagree

What JavaScript engines do otherwise than ECMA-262 says, or each in its own way where it leaves the choice to them, found by comparing them with the semantics (spec 004 FR6).

An engine's profile has to do what the engine does, and the `test262` profile what test262 asserts ([DIFFERENCES.md](../DIFFERENCES.md) has the rule). So this is a list of what the profiles do not do yet. Each line has a program in `crates/differential/programs/` that names the engines that differ from the semantics, and every landing checks that these do and the others do not. The programs that nobody wrote avoid it (`crates/differential/src/grammar.txt` says where), since they would find it again and again. When a profile does as its engine does, or the engine has changed, that check fails. Then the engine's name goes from the program, and with the last one the line here goes too, and the generator stops avoiding it.

The versions are those of `external.toml`: V8 in Node 26.15.1, SpiderMonkey of Firefox 162.0.2, JavaScriptCore 331672.

| Program | What the standard says | V8 | SpiderMonkey | JavaScriptCore |
|---|---|---|---|---|
| `key-converted-twice` | `o[key]++` and `o[key] += 1` convert the key once and keep it (§6.2.5.5) | converts it twice | as the standard | as the standard |
| `with-initializer-first` | in `with (o) { var x = y; }`, `x` is resolved before `y` (§14.3.2.1) | `y` first | as the standard | as the standard |
| `class-keys-before-heritage` | `class extends 0 { [key]… }` throws before the key is computed (§15.7.14) | computes the key first | as the standard | as the standard |
| `literal-order-after-spread` | `{ ...o, set a(v) {}, b: 1 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | as the standard | as the standard |
| `literal-duplicate-after-spread` | `{ ...o, a: 1, b: 2, a: 3 }` defines `a`, then `b` (§13.2.5.6) | `b`, then `a` | as the standard | as the standard |
| `from-async-closes-twice` | `Array.fromAsync` closes an iterator once when one of its values rejects (§27.1.5.4) | twice | as the standard | as the standard |
| `from-async-rejects-later` | after how many jobs `Array.fromAsync` rejects when the iterator throws (§23.1.2.2) | one more | as the standard | as the standard |
| `function-of-a-name-around-it` | a function in a block does not become a variable when a block between has a function of its name (§10.2.11) | becomes one | becomes one | as the standard |
| `no-sum-precise` | `Math.sumPrecise` (§21.3.2.34) | not there yet | as the standard | as the standard |
| `with-asks-once` | reading `x` in `with (o)` asks `o` a second time whether it has `x` (§9.1.1.2.6), and test262 asserts it | asks once | asks once | asks once |
| `array-in-itself` | the text of an array that contains itself has no end (§23.1.3.18), so it is a RangeError | an empty string for the inner one | an empty string for the inner one | as the standard |
| `for-in-over-a-proxy` | leaves the order open in which `for-in` asks a Proxy (§14.7.5.9); the semantics does as the standard's example | prototype, then properties | properties, then prototype | prototype, then properties |

What runs before a generated program (`crates/differential/src/prelude.js`) makes the text of an array inside of itself the same error on all sides, since a program easily puts an array into itself.
