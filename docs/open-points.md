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
| §6.1.6.1 The Number type, §25.1.3.17 NumericToRawBytes | External code may tell NaN values apart, and any encoding of *NaN* may be written | A typed array shows the bits: `NaN` is `7ff8000000000000`, and one that was computed can have the sign bit, `fff8000000000000` (*seen*) | Writes one canonical NaN | Writes one canonical NaN | same everywhere: there is one *NaN*, written as a quiet NaN without sign and payload: `7ff8000000000000`, `7fc00000`, `7e00` |
| §6.1.6.1.3 Number::exponentiate, §21.3.2.27 Math.pow | Approximated for finite operands | A product for `x ** 2`, a square root for `x ** 0.5`, and for the rest the C library of the platform: `10 ** 23` is `1.0000000000000001e+23` on Linux (*seen*) | ? | ? | profile (`mathFunctions`). `v8` and `test262` as V8 with glibc on a processor with fused multiply-add, to the last bit (*seen*: 1,200,000 comparisons with Node on x64), in `EcmaEngine.V8.Libm`; on macOS and Windows the C library is another one. In the other two profiles only a power that is itself a Number, or far outside the range; otherwise unsupported |
| §6.1.6.1.20 Number::toString | Several digit strings can satisfy step 5; the standard recommends the closest one, the even one on a tie | The recommended one, radix 10 (*seen*: 540,000 comparisons) | ? | ? | same everywhere for radix 10 |
| §6.1.6.1.20, other radixes | The same | Its own algorithm (*seen*: `(0.1).toString(3)` ends in `…02201`) | ? | ? | the recommended digits; comparing the other radixes is open |
| §7.1.4.1.3 RoundMVResult | After the 20th digit, rounding may use either neighbour | Rounds the exact value (*seen*: 360,000 comparisons, among them exact halves) | ? | ? | same everywhere: the neighbour that rounds as the exact value does |
| §19.2.5 parseInt | Digits after the 20th may count as 0; radixes other than 2, 4, 8, 10, 16 and 32 may be approximated | Exact up to 2^53; beyond it approximated in those radixes | ? | ? | same everywhere where the value is at most 2^53 or the radix one of the six: exact. Otherwise unsupported |
| §21.1.3.4, §21.2.3.2 toLocaleString of Number, BigInt | Any locale's format | ECMA-402's in English: `1,234.568` (*seen*). At most three digits after the point, rounded from the shortest digits that stand for the Number and not from its value: `(1.0005).toLocaleString()` is `1.001` | The same (*seen*) | The same (*seen*) | same everywhere, for the default locale (*seen*: 460 Numbers, the same in all three engines and here); unsupported with a locale or options (spec 017) |
| §22.1.3.12 String.prototype.localeCompare | Any order that respects canonical equivalence | ICU's order for English, the root collation of Unicode's CLDR (*seen*: 2,601 pairs of ASCII Strings) | ECMA-402, also with ICU | ECMA-402, also with ICU | same everywhere: *+0* for canonically equivalent Strings, ICU's order for ASCII; unsupported for other text and with a locale |
| §22.1.3.26 toLocaleLowerCase, §22.1.3.27 toLocaleUpperCase | The case mappings of the host's locale | Those of English, which are Unicode's (*seen*) | The same | The same | same everywhere: as `toLowerCase` and `toUpperCase`; unsupported with a locale |

## Limits

The standard sets no limits; engines have them (spec 011 FR8).

| What | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|
| Nested calls before the stack is full | Depends on the size of the frames: 12,546 for an empty function (*seen*); then a `RangeError` | Depends on the frames; then an `InternalError`, which the standard does not have (*seen*) | Depends on the frames; then a `RangeError` (*seen*) | profile (`callDepth`, 10,000 for all): the call throws a *RangeError*. Not yet: `InternalError`, so in `spidermonkey` the run stops with a named limit |
| Longest String, in code units | 536,870,888 (*seen*), then a `RangeError` | 1,073,741,822 (*seen*), then a `RangeError` from `repeat`, `padStart` and `padEnd`, and an `InternalError` from everything else | 2,147,483,647 (*seen*), then a `RangeError` | profile (`stringLength`): the same `RangeError`. Not yet: `InternalError`, so there the run stops with the limit `String length` |
| Calls in tail position in strict mode code (§15.10.3) | Count like any other: V8 has no proper tail calls (*seen*) | Count like any other (*seen*) | Do not count (*seen*) | profile (`tailCalls`): they count in `v8` and `spidermonkey` (DIFFERENCES.md), and do not in `javascriptcore` and `test262`, as the standard says |
| Largest BigInt, in bits | 1,073,741,824 (*seen*), then a `RangeError` | 1,048,576 (*seen*), then a `RangeError`. A decimal text ends at 313,592 digits, where 315,652 would fit | 1,048,576 (*seen*), then a `RangeError`. A decimal text ends at 313,592 digits too | profile (`bigIntBits`): the same `RangeError`, from arithmetic, conversions and literals. Not yet: the shorter decimal texts, that V8 gives a `SyntaxError` for a text, or *false* when it compares one, and that SpiderMonkey refuses a literal when it reads the program, also in a function that nobody calls |
| Sums, products and powers of BigInts that would fit | Refused with a `RangeError` where the 64-bit digits that are set aside before are too many (*seen*; `src/objects/bigint.cc`): one more than the longer of two summands with the same sign has, those of both factors, and those of each product on the way to a power. So `a + 1n` is refused when `a` has all 16,777,216 digits. Not for `++`, `--`, `~` and `%`. Also `&` of two negative ones and `^` of a negative and a positive one | The same with its 16,384 digits (*seen*: 13,068 sums, differences and products, and 1,004 powers), but not `&` and `^`. For a power of 2 with one digit it asks for the digits of the result, V8 only for 2 | None: only the result counts (*seen*: the same cases) | profile (`operatorRoom`): the same (`EcmaEngine.BigIntRoom`). Not yet: V8's `&` and `^` |
| Arguments of a call | What fits on the stack: near 125,400 (*seen*), and 62,700 for a constructor; then a `RangeError`. `bind` takes 65,525 | 500,000 (*seen*), then a `RangeError` | What fits on the stack: near 638,740 (*seen*), and half of that for bound functions and proxies; then a `RangeError` | profile (`arguments`: 125,430, 500,000 and 638,740): the `RangeError`. Not yet: V8's smaller numbers for constructors and `bind`, JavaScriptCore's for bound functions and proxies, and SpiderMonkey's `...` in a call of some built-in functions, which takes a few hundred more |
| Digits of a decimal number that is written with an exponent (`1e1000000000`) | None (*seen*: 7,400 texts with exponents of up to 30 digits) | None (*seen*) | None (*seen*) | same everywhere: no limit on the exponent. A power of 10 beyond 10^±1,024 is kept with its factor and never written out (`Ecma.RealTerm.decimal`), and the Number is the one that the written out number has. The digits themselves are written out, and only the length of a String limits them |
| Largest Data Block, in bytes (§6.2.9.1) | Depends on the memory there is; a resizable buffer can reserve 2^45 bytes and not 2^46 (*seen*); then a `RangeError` | 2^34 (*seen*); then a `RangeError`. With too little memory for a smaller one it throws the String `out of memory`, which has no prototype of the standard | 2^34 (*seen*), and one byte less for a resizable `ArrayBuffer`; then a `RangeError` | profile (`dataBlockBytes`: 2^47 in `v8`, 2^34 in the other two): a *RangeError*. A run stops with a named limit at a block of more than 16,777,216 bytes. Not yet: the byte less in JavaScriptCore |

## Functions, errors and source text

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §10.2.9 SetFunctionName, step 6 | "Optionally" keep the prefix in [[InitialName]] | Yes: `function get size() { [native code] }` (*seen*) | Yes | Yes | same everywhere: kept |
| §10.2.4 AddRestrictedFunctionProperties, §17.1 | Functions that are not strict may have own properties *"caller"* and *"arguments"*; without them, reading `f.caller` reaches the accessor of %Function.prototype%, which throws | No own ones, but `f.caller` is *null* and does not throw (*seen*) | ? | ? | same everywhere: as the text says, a *TypeError*. Two tests of test262 use `arguments.callee.caller` and fail with it |
| §10.3.3 BuiltinCallOrConstruct, step 9 | Extra initialization of the callee's context | None observable | None observable | None observable | same everywhere: none |
| §11.1.6 ParseText, step 4 | How many errors, and in which order | Reports one, the first | Reports one | Reports one | same everywhere: one for a text that does not parse, and otherwise one for each early error |
| §14.7.5.9 EnumerateObjectProperties | The order in which `for-in` asks a Proxy, or an object with one among its prototypes | First the keys and the prototype of every object of the chain; then, before each key, whether an object of the chain still has it (*seen*) | First the keys, all properties and the prototype of every object of the chain; then the keys, without asking again (*seen* in Firefox 162.0.2's shell) | As V8 (*seen* in build 331672) | same everywhere for now: as the standard's own example, one property before each key, and the prototype after them. Each profile has to do as its engine does |
| §14.16 `debugger` | A debugging facility may act | None without a debugger | None | None | same everywhere: none |
| §17 Error handling | Extensions to syntax and to error properties | `Error.captureStackTrace`, `error.stack` | `error.stack`, `fileName`, `lineNumber` | `error.stack`, `line`, `column` | not modeled |
| §18 Built-in objects | In which order a built-in object gets its properties, which `Reflect.ownKeys` shows | `length`, `name`, `prototype`, `groupBy`, `Symbol.species` for `Map` (*seen*) | Its own order | Its own order | same everywhere: the order of the standard's clauses, which is no engine's |
| §20.2.3.5 Function.prototype.toString | Any `NativeFunction` text for built-in functions | `function map() { [native code] }`, without a name for a bound function (*seen*) | Line breaks around `[native code]` | Line breaks around `[native code]` | profile (`nativeCode`) |
| §22.2.6.13.1 EscapeRegExpPattern | Any text of a literal that means the same pattern | A backslash before each `/` that is not in a class, and line terminators as escapes (*seen*) | ? | ? | same everywhere: as V8 |
| Annex B | Normative for web browsers only | On | On | On | profile (`annexB`; off in `strictSpec`) |
| Annex B.3.6 [[IsHTMLDDA]] | Hosts may have such objects | `document.all` in Chromium, none in Node | `document.all` | `document.all` | host |

## Math

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §21.3.2 `acos`, `acosh`, `asin`, `asinh`, `atan`, `atanh`, `atan2`, `cbrt`, `cos`, `cosh`, `exp`, `expm1`, `hypot`, `log`, `log1p`, `log10`, `log2`, `sin`, `sinh`, `tan`, `tanh` | An approximation, except for the special cases that the standard lists | Its own code, most of it ports of fdlibm | ? | ? | profile (`mathFunctions`): `v8` and `test262` compute as V8 does, to the last bit (*seen*: 69,000 comparisons), in `EcmaEngine.V8.Fdlibm`. Unsupported in the other two |
| §21.3.2.33 `sqrt` | Nothing: the Number nearest to the root | The nearest (*seen*) | The nearest | The nearest | same everywhere: `EcmaEngine.Binary64.view_sqrt` |
| §21.3.2.28 `random` | Any Number from 0 to 1 | | | | choice, in every profile |

## Dates and locales

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §21.4.1.19 to §21.4.1.24 The local time zone | Any zone, with rules that change over time | The machine's | The machine's | The machine's | UTC in every run so far: the operations have the steps that the standard gives to an implementation with UTC only. A choice of the zone needs the time zone database |
| §21.4.1.28 MakeDay | An argument can be "out of range" | A year beyond ±1,000,000 or a month beyond ±10,000,000, even where the day leads back into the range of dates (*seen*) | ? | ? | profile (`dayLimits`): V8's in `v8`, none in the others |
| §21.4.3.1 Date.now | The current time | | | | choice, in every profile |
| §21.4.3.2 Date.parse | Any answer for a String that is not in the standard's format | Reads `Jan 5 2020`, `1/2/70`, `5 March 1999 5:30 PM EST` and more; a text without an offset is local time (*seen*: 1,300,000 random Strings) | ? | ? | profile (`otherDates`): `v8` and `test262` as V8 (`EcmaEngine.V8.dateOf`). Unsupported in the other two |
| §21.4.4.41.3 TimeZoneString | A time zone name in parentheses, or none | `(Coordinated Universal Time)` for UTC (*seen*) | ? | ? | profile (`utcName`): V8's in the three engine profiles, none in `test262` |
| §21.4.4 toLocaleString and its two companions | Any locale's format | ECMA-402's in English: `12/28/2026, 1:05:00 PM` (*seen*). The years before 1 are those of BC, without a sign | The same (*seen*) | The same (*seen*) | same everywhere, for the default locale (*seen*: 150 dates, the same in all three engines and here); unsupported with a locale or options (spec 017) |

## Arrays

| Clause | What the standard allows | `v8` | `spidermonkey` | `javascriptcore` | Run |
|---|---|---|---|---|---|
| §23.1.3.30.1 SortIndexedProperties, step 4 | Any sequence of calls to the comparator; any order when the comparator is inconsistent | TimSort, with fewer than 8 values by inserting; the values of a TypedArray by halves. `[3,1,2,5,4]` calls it with 1,3 2,3 2,1 5,2 5,3 4,3 4,5 (*seen*: every call for 90 arrays of up to 150 elements) | Merge sort | Merge sort | same everywhere: V8's sequence. The other two engines have the same result for a consistent comparator, and their calls come in another order |
| §23.1.3.32 Array.prototype.toLocaleString | Any separator | `,` (*seen*) | `,` | `,` | same everywhere: `,` |

## Agents, jobs and shared memory

| Clause | What the standard allows | Run |
|---|---|---|
| §9.3.1 InitializeHostDefinedRealm, steps 12 to 14 | The global object and the global *this* value | host |
| §9.5 Jobs | Steps before and after each job, the order of jobs from different sources, error reports | host; the order of Promise jobs is the standard's. In the test host a job of HostEnqueueGenericJob or HostEnqueueTimeoutJob that is ready goes after the next Promise job |
| §9.6 [[CanBlock]] | Whether an agent can block | host; every agent of the test host can, unless a request says that the first one cannot |
| §9.7 Agent clusters | Which agent takes the next step | choice (`interleave`). An agent that is in the middle of an event of shared memory finishes it first |
| §9.6 [[LittleEndian]] | Either byte order | same everywhere: little-endian (*seen* in V8) |
| §9.6 [[IsLockFree1]], [[IsLockFree2]], [[IsLockFree8]] | Either answer | same everywhere: lock-free |
| §9.9.3 Execution | Which objects and symbols that are not live go, and when | choice (`collect`), of those that can't be reached any more: right before a WeakRef gives its target, and whenever the environment collects garbage. The test host does when a program calls `$262.gc`, and the runner then takes everything, as the engines' own `gc` does. An engine can take more or less: here a variable keeps its object even if nothing will read it, and all three let it go (*seen*); `docs/engine-disagreements.md` has the other differences |
| §9.10 ClearKeptObjects | When it is called | host; in the test host when an agent has no Promise job left, as in all three engines |
| §9.12 CleanupFinalizationRegistry | Whether and when it is called, and with which cell first | host; in the test host it is a job of the realm of the registry, enqueued when cells of it lose their targets. The cell that was registered first goes first. V8 and JavaScriptCore mostly begin with the last one, and SpiderMonkey has an order of its own, which also depends on what ran before in the same process (*seen*) |
| §16.2.1.10 HostLoadImportedModule | How a specifier names a module | host |
| §25.1.3.15 GetRawBytesFromSharedBlock, step 6, and the other reads of shared memory (§29) | "nondeterministically chosen byte values": any that make the execution a valid one | same everywhere: the bytes that were written last, in the order in which the agents take their steps, which is a choice of the run. Where two accesses are in a data race (§29.9), the run stops as unsupported (spec 013 DEC-2) |
| §25.4.3.14 DoWait, step 22 | An additional timeout | host; one millisecond in the test host, so that an agent waits as long as it was asked to, although a time value is a whole number of milliseconds. When it goes on after that is a choice |
| §25.1.3.8, §25.2.2.4 Resizing a buffer | The host may do it | host; the test host leaves it to the steps |

## Order of parsing and checking

§19.2.1.1 PerformEval lets an implementation find syntax errors and early errors in any order. One text can have both, and then the kind of error is the same, a *SyntaxError*; only its message differs, which the standard does not specify.
