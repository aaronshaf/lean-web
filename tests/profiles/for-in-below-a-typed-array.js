// not yet: v8, javascriptcore
// The standard leaves `for-in` open where a TypedArray is among the objects (§14.7.5.9); the semantics does as the standard's example. V8 and JavaScriptCore leave out those keys of its prototypes that are
// the text of a Number, such as `1.5` and `NaN` and not `01` or `1e3`: for these the TypedArray answers itself, that it has not got them (§7.1.21, §10.4.5.2).
const keys = (object) => { const all = []; for (const key in object) all.push(key); return all.join(' '); };
const below = (object) => Object.setPrototypeOf(object, { 0: 'zero', 7: 'seven', a: 'a', '1.5': 'half', '-0': 'minus', 'NaN': 'none', '01': 'two', '1e3': 'thousand' });
log(keys(below(new Float32Array(0))));
log(keys(below(new Float32Array(1))));
log(keys(below([])), 7 in below(new Float32Array(0)));
/* v8, javascriptcore:
"a 01 1e3"
"0 a 01 1e3"
"0 7 a 1.5 -0 NaN 01 1e3" false
spidermonkey, test262:
"0 7 a 1.5 -0 NaN 01 1e3"
"0 7 a 1.5 -0 NaN 01 1e3"
"0 7 a 1.5 -0 NaN 01 1e3" false
*/
