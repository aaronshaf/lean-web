// not yet: spidermonkey
// Each time that a promise is resolved with an object, the object is asked for `then` (§27.2.1.3): here once for the promise, and once for the one that `catch` gives. SpiderMonkey leaves the second one out
// when nothing holds what `catch` gives.
const asked = (label, use) => use(new Proxy({}, { get(target, key) { log(label, key); return target[key]; } }));
let kept;
asked('let go', (object) => { Promise.resolve(object).catch(() => {}); });
asked('kept', (object) => { kept = Promise.resolve(object).catch(() => {}); });
/* v8, javascriptcore, test262:
"let go" "then"
"kept" "then"
"let go" "then"
"kept" "then"
spidermonkey:
"let go" "then"
"kept" "then"
"kept" "then"
*/
