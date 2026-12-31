// not yet: v8
// An assignment finds what its left side names before it evaluates the right side (§13.15.2), and writes there, though the name is gone from there by then. V8 looks for the name a second time.
const object = { z: 1 };
log(new Function('object', 'let z = 0; with (object) { z = (delete object.z, 5); } return [z, object.z].join();')(object));
const later = {};
log(new Function('object', 'let z = 0; with (object) { z = (object.z = 1, 5); } return [z, object.z].join();')(later));
log(new Function("var x = 1; function f() { x = (eval('var x = 5'), 2); return x; } return [f(), x].join();")());
log(new Function("eval('var fresh = 1'); fresh = (delete fresh, 0); return Object.hasOwn(globalThis, 'fresh');")());
/* v8:
"5,"
"0,5"
"2,1"
true
spidermonkey, javascriptcore, test262:
"0,5"
"5,1"
"5,2"
false
*/
