// mode: strict
// not yet: javascriptcore
// A property that is read-only in a prototype cannot be written in the object that inherits it (§10.1.9.2), and the characters of a String object are read-only (§10.4.3). JavaScriptCore writes them, and
// refuses as it should for a frozen array.
const written = (prototype) => {
  const object = Object.create(prototype);
  try { object[1] = 0; } catch (error) { return error.name; }
  return object[1];
};
log(written(Object('abc')), written(Object.create(Object('abc'))), written(Object.freeze([1, 2])), Reflect.set(Object.create(Object('abc')), 1, 0));
/* v8, spidermonkey, test262:
"TypeError" "TypeError" "TypeError" false
javascriptcore:
0 0 "TypeError" true
*/
