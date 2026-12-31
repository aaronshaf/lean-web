// not yet: javascriptcore
// The getter and the setter of `Iterator.prototype[Symbol.toStringTag]` have the names of their key (§10.2.9, §18). In JavaScriptCore they lack that of the symbol, in their text too.
const { get, set } = Object.getOwnPropertyDescriptor(Iterator.prototype, Symbol.toStringTag);
log(get.name, set.name, get.toString().split('(')[0], set.toString().split('(')[0]);
/* v8, test262:
"get [Symbol.toStringTag]" "set [Symbol.toStringTag]" "function get [Symbol.toStringTag]" "function set [Symbol.toStringTag]"
spidermonkey:
"get [Symbol.toStringTag]" "set [Symbol.toStringTag]" "function [Symbol.toStringTag]" "function [Symbol.toStringTag]"
javascriptcore:
"get " "set " "function " "function "
*/
