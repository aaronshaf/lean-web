// not yet: v8, spidermonkey, javascriptcore
// The `arguments` that a function says it was called with have the value that a parameter has now, where the engine keeps the parameter in
// the frame of the call: no closure, no `arguments` and no `eval` of the function can reach it. Here they are those of the call.
function kept(a) { a = 5; return kept.arguments[0]; }
function shared(a) { const read = () => a; a = 5; return shared.arguments[0]; }
function both(a) { a = 5; return arguments[0] + both.arguments[0]; }
log(kept(1), shared(1), both(1));
// In SpiderMonkey that is so for a rest parameter, too: its array stands in the place of the first of its arguments.
function rest(a, ...more) { return [...rest.arguments].map((x) => Array.isArray(x) ? x.length : x).join(); }
function sharedRest(...more) { const read = () => more; return [...sharedRest.arguments].map((x) => Array.isArray(x) ? x.length : x).join(); }
log(rest(7, 8, 9), rest(7), sharedRest(7, 8));
/* v8, javascriptcore:
5 1 6
"7,8,9" "7" "7,8"
spidermonkey:
5 1 6
"7,2,9" "7" "7,8"
test262:
1 1 6
"7,8,9" "7" "7,8"
*/
