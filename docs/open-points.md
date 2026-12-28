# Open points

Where ECMA-262 lets an implementation choose, what each engine answers, and what a run does with it (spec 012 FR8). The entries follow the standard's clauses, ES2026. "Implementation-defined", "implementation-approximated" and "host-defined" are its terms (§4.2).

**How a run treats a point:**

- **profile**: `EcmaEngine.Profile` fixes the answer, so a run follows one engine family, or what test262 asserts (the `test262` profile, spec 002 FR1).
- **same everywhere**: the engines agree, and the model gives that answer in every profile.
- **choice**: the run takes it from its choice stream, so a check can cover every allowed answer (spec 014 FR3).
- **host**: the host answers through `Ecma.HostOps` (spec 011 FR12).
- **unsupported**: the model has no answer yet, and a run that needs one stops and says so (spec 004 FR17). It never guesses.

**How sure an answer is.** Where it says *seen*, the answer was observed: in Node 26.15.1, in the shell of Firefox 162.0.2, or in JavaScriptCore's build 331672. The rest comes from the engines' documentation and sources; "?" means nobody has checked, and no run depends on it yet.

## Numbers and strings

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §6.1.6.1 The Number type | External code may tell NaN values apart | A typed array shows the bits: `NaN` is `7ff8000000000000`, `-NaN` is `fff8000000000000` (*seen*) | Writes one canonical NaN | Writes one canonical NaN | unsupported (typed arrays are not in M1); `Binary64.toBits` gives `7ff8000000000000` |
| §6.1.6.1.3 Number::exponentiate | Approximated for finite operands | Not correctly rounded: `10 ** 23` is `1.0000000000000001e+23` (*seen*) | ? | ? | same everywhere where the power is itself a Number, or far outside the range; otherwise unsupported |
| §6.1.6.1.20 Number::toString | Several digit strings can satisfy step 5; the standard recommends the closest one, the even one on a tie | The recommended one, radix 10 (*seen*: 540,000 comparisons) | ? | ? | same everywhere for radix 10 |
| §6.1.6.1.20, other radixes | The same | Its own algorithm (*seen*: `(0.1).toString(3)` ends in `…02201`) | ? | ? | the recommended digits; comparing the other radixes is open |
| §7.1.4.1.3 RoundMVResult | After the 20th digit, rounding may use either neighbour | Rounds the exact value (*seen*: 360,000 comparisons, among them exact halves) | ? | ? | same everywhere: the neighbour that rounds as the exact value does |
| §19.2.5 parseInt | Digits after the 20th may count as 0; radixes other than 2, 4, 8, 10, 16 and 32 may be approximated | Exact up to 2^53; beyond it approximated in those radixes | ? | ? | same everywhere where the value is at most 2^53 or the radix one of the six: exact. Otherwise unsupported |
| §21.1.3.4, §21.2.3.2 toLocaleString of Number, BigInt | Any locale's format | ECMA-402 | ECMA-402 | ECMA-402 | unsupported |
| §22.1.3.12 String.prototype.localeCompare | Any order that respects canonical equivalence | ECMA-402 | ECMA-402 | ECMA-402 | unsupported |

## Limits

The standard sets no limits; engines have them (spec 011 FR8).

| What | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|
| Nested calls before the stack is full | Depends on the size of the frames: 12,546 for an empty function (*seen*); then a `RangeError` | Depends on the frames; then an `InternalError`, which the standard does not have (*seen*) | Depends on the frames; then a `RangeError` (*seen*) | profile (`callDepth`, 10,000 for all): the call throws a *RangeError*, and in `spidermonkey` the run stops with a named limit |
| Longest String, in code units | 536,870,888 (*seen*), then a `RangeError` | 1,073,741,822 | 2,147,483,647 | profile (`stringLength`): the run stops with a named limit |
| Calls in tail position in strict mode code (§15.10.3) | Count like any other: V8 has no proper tail calls (*seen*) | Count like any other (*seen*) | Do not count (*seen*) | profile (`tailCalls`): they count in `v8` and `spidermonkey` (DIFFERENCES.md), and do not in `javascriptcore` and `test262`, as the standard says |
| Largest BigInt, in bits | 1,073,741,824 (*seen*), then a `RangeError` | 1,048,576 | 1,048,576 | profile (`bigIntBits`): the run stops with a named limit |

## Functions, errors and source text

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §10.2.9 SetFunctionName, step 6 | "Optionally" keep the prefix in [[InitialName]] | Yes: `function get size() { [native code] }` (*seen*) | Yes | Yes | same everywhere: kept |
| §10.2.4 AddRestrictedFunctionProperties, §17.1 | Functions that are not strict may have own properties *"caller"* and *"arguments"*; without them, reading `f.caller` reaches the accessor of %Function.prototype%, which throws | No own ones, but `f.caller` is *null* and does not throw (*seen*) | ? | ? | same everywhere: as the text says, a *TypeError*. Two tests of test262 use `arguments.callee.caller` and fail with it |
| §10.3.3 BuiltinCallOrConstruct, step 9 | Extra initialization of the callee's context | None observable | None observable | None observable | same everywhere: none |
| §11.1.6 ParseText, step 4 | How many errors, and in which order | Reports one, the first | Reports one | Reports one | same everywhere: one for a text that does not parse, and otherwise one for each early error |
| §14.7.5.9 EnumerateObjectProperties | The order in which `for-in` asks a Proxy, or an object with one among its prototypes | The prototype first, then the properties (*seen*) | The properties first (*seen* in Firefox 162.0.2's shell) | The prototype first (*seen* in build 331672) | same everywhere for now: the properties first, as the standard's own example does. The profile for V8 has to do as V8 does, for comparisons with Node |
| §14.16 `debugger` | A debugging facility may act | None without a debugger | None | None | same everywhere: none |
| §17 Error handling | Extensions to syntax and to error properties | `Error.captureStackTrace`, `error.stack` | `error.stack`, `fileName`, `lineNumber` | `error.stack`, `line`, `column` | not modeled |
| §18 Built-in objects | In which order a built-in object gets its properties, which `Reflect.ownKeys` shows | `length`, `name`, `prototype`, `groupBy`, `Symbol.species` for `Map` (*seen*) | Its own order | Its own order | same everywhere: the order of the standard's clauses, which is no engine's |
| §20.2.3.5 Function.prototype.toString | Any `NativeFunction` text for built-in functions | `function map() { [native code] }`, without a name for a bound function (*seen*) | Line breaks around `[native code]` | Line breaks around `[native code]` | profile (`nativeCode`) |
| Annex B | Normative for web browsers only | On | On | On | profile (`annexB`; off in `strictSpec`) |
| Annex B.3.2 Functions in blocks | Two functions with one name in the same block: read literally, neither also becomes a `var` binding, because replacing one with a `var` conflicts with the other | The name becomes a `var` binding (*seen*) | ? | ? | same everywhere: as the text says. test262 has no test for it |
| Annex B.3.6 [[IsHTMLDDA]] | Hosts may have such objects | `document.all` in Chromium, none in Node | `document.all` | `document.all` | host |

## Math

`Math.sin`, `cos`, `tan`, their inverses and hyperbolic versions, `exp`, `expm1`, `log`, `log1p`, `log2`, `log10`, `cbrt`, `hypot`, `pow` (§21.3.2) are implementation-approximated, except for the special cases the standard lists. V8 uses ports of fdlibm. **Unsupported** in M1; the `v8` profile will follow V8's algorithms.

`Math.random` (§21.3.2.27) is always a **choice**, and so is `Date.now` (§21.4.3.1): no profile fixes them.

## Dates and locales

| Clause | What the standard allows | Run |
|---|---|---|
| §21.4.1 The local time zone | Any zone, with rules that change over time | choice of the zone; rules from the version set's time zone database. Unsupported in M1 |
| §21.4.3.2 Date.parse | Any answer for a String that is not in the standard's format | profile. Unsupported in M1. V8 reads `2020-01-01 10:00` and `Jan 5 2020` as local times (*seen*) |
| §21.4.4.41.3 TimeZoneString | A time zone name in parentheses, or none | profile. Unsupported in M1. V8 writes one (*seen*) |
| §21.4.4 toLocaleString and its two companions | Any locale's format | ECMA-402 in all three engines. Unsupported |

## Arrays

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §23.1.3.30.1 SortIndexedProperties, step 4 | Any sequence of calls to the comparator; any order when the comparator is inconsistent | Binary insertion for short arrays, then merging runs (TimSort). `[3,1,2,5,4]` calls it with 1,3 2,3 2,1 5,2 5,3 4,3 4,5 (*seen*) | Merge sort | Merge sort | unsupported (not in M1) |
| §23.1.3.32 Array.prototype.toLocaleString | Any separator | `,` (*seen*) | `,` | `,` | same everywhere: `,` |

## Agents, jobs and shared memory

| Clause | What the standard allows | Run |
|---|---|---|
| §9.3.1 InitializeHostDefinedRealm, steps 12 to 14 | The global object and the global *this* value | host |
| §9.5 Jobs | Steps before and after each job, the order of jobs from different sources, error reports | host; the order of Promise jobs is the standard's |
| §9.6 [[LittleEndian]] | Either byte order | same everywhere: little-endian (*seen* in V8) |
| §9.6 [[IsLockFree1]], [[IsLockFree2]], [[IsLockFree8]] | Either answer | same everywhere: lock-free |
| §9.10 CleanupFinalizationRegistry | Whether and when it is called | choice. Unsupported in M1 |
| §16.2.1.10 HostLoadImportedModule | How a specifier names a module | host |
| §25.4.3.14 DoWait, step 22 | An additional timeout | choice. Unsupported in M1 |
| §25.1.3.7, §25.2.2.3 Resizing a buffer | The host may do it | host. Unsupported in M1 |

## Order of parsing and checking

§19.2.1.1 PerformEval lets an implementation find syntax errors and early errors in any order. One text can have both, and then the kind of error is the same, a *SyntaxError*; only its message differs, which the standard does not specify.
