// `caller` and `arguments` of functions of another realm: by the text the getters throw for these and give no caller of another realm, and no engine does either.
const other = $262.createRealm().global;
const attempt = (run) => { try { return run(); } catch (error) { return error.name; } };
const getter = (name, realm = globalThis) => Object.getOwnPropertyDescriptor(realm.Function.prototype, name)?.get;
const name = (what) => what === null ? 'null' : typeof what === 'function' ? what.name : typeof what === 'object' ? 'object' : String(what);
const theirs = other.eval('(function theirs() { return [theirs.caller, theirs.arguments]; })');
log('their function', attempt(() => name(getter('caller').call(theirs))), attempt(() => name(getter('arguments').call(theirs))));
log('their strict function', attempt(() => name(getter('caller').call(other.eval('(function () { "use strict"; })')))));
log('called by ours', attempt(() => { const ours = function ours() { return theirs(1); }; return ours().map(name).join(); }));
function asked() { return asked.caller; }
other.asked = asked;
log('called by theirs', attempt(() => name(other.eval('(function caller() { return asked(); })')())), attempt(() => name(other.eval('(function caller() { "use strict"; return [asked()][0]; })')())));
log('called by their script', attempt(() => String(other.eval('asked()'))));
// Whose object the arguments are: that of the realm of the getter, or of the function.
other.get = getter('arguments');
const realm = (object, key) => object === globalThis[key].prototype ? 'ours' : object === other[key].prototype ? 'theirs' : 'neither';
log('whose object', attempt(() => { const a = other.eval('(function g(x) { return get.call(g); })')(1); return [a.length, realm(Object.getPrototypeOf(a), 'Object'), typeof a.callee].join(); }));
log('of theirs', attempt(() => { const a = theirs(1, 2)[1]; return [a.length, realm(Object.getPrototypeOf(a), 'Object'), a.callee === theirs].join(); }));
/* v8, spidermonkey:
"their function" "null" "null"
"their strict function" "TypeError"
"called by ours" "ours,object"
"called by theirs" "caller" "null"
"called by their script" "() => String(other.eval('asked()'))"
"whose object" "1,ours,function"
"of theirs" "2,theirs,true"
javascriptcore:
"their function" "null" "null"
"their strict function" "TypeError"
"called by ours" "ours,object"
"called by theirs" "caller" "null"
"called by their script" "null"
"whose object" "1,theirs,function"
"of theirs" "2,theirs,true"
test262:
"their function" "TypeError" "TypeError"
"their strict function" "TypeError"
"called by ours" "ours,object"
"called by theirs" "caller" "null"
"called by their script" "() => String(other.eval('asked()'))"
"whose object" "TypeError"
"of theirs" "2,theirs,true"
*/
