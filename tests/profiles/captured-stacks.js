// `Error.captureStackTrace`: V8 gives an object an accessor, and the other two a data property, JavaScriptCore also where the object does not allow it. What the String says is
// not here yet.
const attempt = (action) => { try { return action(); } catch (error) { return error.name; } };
const capture = Error.captureStackTrace;
log(typeof capture, capture && capture.name, capture && capture.length);
if (capture) {
  const shown = (object) => { const p = Object.getOwnPropertyDescriptor(object, 'stack'); return p === undefined ? 'none' : ('value' in p ? typeof p.value + (p.writable ? 'w' : '-') : typeof p.get + ' ' + typeof p.set) + (p.enumerable ? 'e' : '-') + (p.configurable ? 'c' : '-'); };
  const after = (object, ...more) => attempt(() => { capture(object, ...more); return shown(object); });
  log(after({}), after([]), after({ stack: 1 }), after({ get stack() { return 1; } }));
  log(after(Object.freeze({})), after(Object.freeze({ stack: 1 })), after(Object.preventExtensions({ stack: 1 })), after(Object.defineProperty({}, 'stack', { value: 1, writable: true })));
  log(after(1), after(undefined), attempt(() => String(capture({}))), after({}, () => 1), after({}, 1));
  const asked = [];
  log(attempt(() => { capture(new Proxy({}, new Proxy({}, { get(_, trap) { asked.push(trap); } }))); return 'no error'; }), asked.join());
  const object = {};
  capture(object);
  object.stack = 5;
  log(shown(object), object.stack);
  const heir = Object.create(object);
  log(heir.stack, (heir.stack = 6, object.stack), shown(heir));
  const { get, set } = Object.getOwnPropertyDescriptor(object, 'stack');
  if (get) log(get.name === '', get.length, set.name === '', set.length, get.call({}), get.call(1), set.call({}, 1), attempt(() => get.call(new Proxy(object, {}))));
}
/* v8:
"function" "captureStackTrace" 2
"function function-c" "function function-c" "function function-c" "function function-c"
"TypeError" "TypeError" "TypeError" "TypeError"
"TypeError" "TypeError" "undefined" "function function-c" "function function-c"
"TypeError" ""
"function function-c" 5
5 6 "none"
true 0 true 1 undefined undefined undefined undefined
spidermonkey:
"function" "captureStackTrace" 2
"stringw-c" "stringw-c" "stringw-c" "stringw-c"
"TypeError" "TypeError" "stringw-c" "TypeError"
"TypeError" "TypeError" "undefined" "stringw-c" "stringw-c"
"no error" "defineProperty"
"numberw-c" 5
5 5 "numberwec"
javascriptcore:
"function" "captureStackTrace" 0
"stringw-c" "stringw-c" "stringw-c" "stringw-c"
"stringw-c" "stringw-c" "stringw-c" "stringw-c"
"TypeError" "TypeError" "undefined" "stringw-c" "stringw-c"
"no error" ""
"numberw-c" 5
5 5 "numberwec"
test262:
"undefined" undefined undefined
*/
