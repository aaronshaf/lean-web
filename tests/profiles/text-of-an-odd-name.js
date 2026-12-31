// The text of a built-in function has to have the syntax of a |NativeFunction|, with a |PropertyName|, and that has to be the function's [[InitialName]] (§20.2.3.5). `$&` and others are
// none, and the engines write them all the same. test262 asks for the syntax (built-ins/Function/prototype/toString/built-in-function-object.js), so here such a function has no name in its text.
const text = (f) => Function.prototype.toString.call(f).replace(/\s*\[native code\]\s*/, ' .. ');
for (const name of ['$&', '$+', '$`', "$'", '$_', '$1']) log(text(Object.getOwnPropertyDescriptor(RegExp, name).get), Object.getOwnPropertyDescriptor(RegExp, name).get.name);
/* v8:
"function get $&() { .. }" "get $&"
"function get $+() { .. }" "get $+"
"function get $`() { .. }" "get $`"
"function get $'() { .. }" "get $'"
"function get $_() { .. }" "get $_"
"function get $1() { .. }" "get $1"
spidermonkey, javascriptcore:
"function $&() { .. }" "get $&"
"function $+() { .. }" "get $+"
"function $`() { .. }" "get $`"
"function $'() { .. }" "get $'"
"function $_() { .. }" "get $_"
"function $1() { .. }" "get $1"
test262:
"function () { .. }" "get $&"
"function () { .. }" "get $+"
"function () { .. }" "get $`"
"function () { .. }" "get $'"
"function get $_() { .. }" "get $_"
"function get $1() { .. }" "get $1"
*/
