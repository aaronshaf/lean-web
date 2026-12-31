// not yet: spidermonkey
// A parameter has no value before its place in the list is reached, and who asks for it earlier gets a ReferenceError (§10.2.11, §9.1.1.1.6). In SpiderMonkey a name of a pattern is `undefined` then when a function
// asks, and what a function writes to it is lost; it does as the standard says when the pattern itself asks, when no pattern is around the name, and for `let` and `catch`.
const seen = (name, f) => { let value = 'nothing'; try { f((other) => { value = other; }); } catch (error) { value = error.name; } log(name, value); };
seen('an array', (say) => (([p = (() => say(p))()] = []) => 0)());
seen('an object', (say) => (({ p = (() => say(p))() }) => 0)({}));
seen('a later name', (say) => (([p = (() => say(typeof q))(), q] = []) => 0)());
seen('a name that is written', (say) => (([p = (() => { p = 'written'; })()] = []) => say(p))());
seen('the pattern itself', (say) => (([p = say(p)] = []) => 0)());
seen('no pattern', (say) => ((p = (() => say(p))()) => 0)());
seen('let', (say) => { let [p = (() => say(p))()] = []; });
seen('catch', (say) => { try { throw []; } catch ([p = (() => say(p))()]) { } });
/* v8, javascriptcore, test262:
"an array" "ReferenceError"
"an object" "ReferenceError"
"a later name" "ReferenceError"
"a name that is written" "ReferenceError"
"the pattern itself" "ReferenceError"
"no pattern" "ReferenceError"
"let" "ReferenceError"
"catch" "ReferenceError"
spidermonkey:
"an array" undefined
"an object" undefined
"a later name" "undefined"
"a name that is written" undefined
"the pattern itself" "ReferenceError"
"no pattern" "ReferenceError"
"let" "ReferenceError"
"catch" "ReferenceError"
*/
