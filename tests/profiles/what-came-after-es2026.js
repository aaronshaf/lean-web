// not yet: v8, spidermonkey, javascriptcore
// What the standard got after ES2026 and engines have already. test262's tests of it are left out by their features, so
// the profile of test262 has the text of ES2026.
const parses = (text) => { try { new Function(text); return true; } catch { return false; } };
const has = (object, names) => names.map((name) => typeof object?.[name]).join();
log(parses('{ using x = null; }'), parses('async () => { await using x = null; }'));
log(has(Symbol, ['dispose', 'asyncDispose']));
log(has(globalThis, ['DisposableStack', 'AsyncDisposableStack', 'SuppressedError']));
log(has(Iterator.prototype, [Symbol.dispose ?? '']), has(Atomics, ['pause']));
log(has(Iterator, ['zip', 'zipKeyed']), has(Iterator.prototype, ['chunks', 'windows', 'includes', 'join']));
/* v8:
true true
"symbol,symbol"
"function,function,function"
"function" "function"
"undefined,undefined" "undefined,undefined,undefined,undefined"
spidermonkey, javascriptcore:
true true
"symbol,symbol"
"function,function,function"
"function" "function"
"function,function" "function,function,function,function"
test262:
false false
"undefined,undefined"
"undefined,undefined,undefined"
"undefined" "undefined"
"undefined,undefined" "undefined,undefined,undefined,undefined"
*/
