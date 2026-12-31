// not yet: javascriptcore
// To write a property, an object looks for the nearest one with that name in its prototypes, and what is behind that one says nothing (§10.1.9.2). For an index JavaScriptCore goes on to a setter, a Proxy or a
// read-only property behind a plain one.
const seen = [];
const written = (key, below) => {
  seen.length = 0;
  const object = Object.create({ [key]: 'near', __proto__: below });
  try { (function () { 'use strict'; object[key] = 'new'; })(); } catch (error) { seen.push(error.name); }
  return `${seen.join()} ${object[key]}`;
};
for (const key of [1, 'a']) {
  log(written(key, { set [key](value) { seen.push('setter'); } }), written(key, new Proxy({}, { set(...operands) { seen.push('trap'); return Reflect.set(...operands); } })), written(key, Object.freeze({ [key]: 'far' })));
}
/* v8, spidermonkey, test262:
" new" " new" " new"
" new" " new" " new"
javascriptcore:
"setter near" "trap new" "TypeError near"
" new" " new" " new"
*/
