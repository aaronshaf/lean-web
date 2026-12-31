// Whether the text of a getter or setter says what it is, the standard leaves to the implementation, for each function (§10.2.9 step 6.b.ii, §20.2.3.5). V8 always says it, and
// SpiderMonkey never. JavaScriptCore does for `__proto__`, `size`, `Symbol.species` and others, 37 of 187 in all.
const head = (f) => Function.prototype.toString.call(f).split('(')[0];
const of = (object, ...keys) => keys.map((key) => { const { get, set } = Object.getOwnPropertyDescriptor(object, key); return [get, set].filter(Boolean).map(head).join(' and '); }).join('; ');
const TypedArray = Object.getPrototypeOf(Int8Array);
log(of(Object.prototype, '__proto__'), of(Function.prototype, 'caller', 'arguments'));
log(of(Map, Symbol.species), of(Map.prototype, 'size'), of(Symbol.prototype, 'description'));
log(of(RegExp.prototype, 'source', 'flags', 'global'), of(RegExp, 'input', '$_', '$1'));
log(of(ArrayBuffer.prototype, 'byteLength', 'resizable'), of(DataView.prototype, 'buffer', 'byteLength', 'byteOffset'));
log(of(TypedArray.prototype, 'buffer', 'length', Symbol.toStringTag));
log(of(Iterator.prototype, 'constructor'), of(AsyncDisposableStack.prototype, 'disposed'));
log(Object.getOwnPropertyDescriptor(DataView.prototype, 'buffer').get.name, Object.getOwnPropertyDescriptor(RegExp, 'input').set.name);
/* v8:
"function get __proto__ and function set __proto__" "function get caller and function set caller; function get arguments and function set arguments"
"function get [Symbol.species]" "function get size" "function get description"
"function get source; function get flags; function get global" "function get input and function set input; function get $_ and function set $_; function get $1 and function set $1"
"function get byteLength; function get resizable" "function get buffer; function get byteLength; function get byteOffset"
"function get buffer; function get length; function get [Symbol.toStringTag]"
"function get constructor and function set constructor" "function get disposed"
"get buffer" "set input"
spidermonkey:
"function __proto__ and function __proto__" "function caller and function caller; function arguments and function arguments"
"function [Symbol.species]" "function size" "function description"
"function source; function flags; function global" "function input and function input; function $_ and function $_; function $1"
"function byteLength; function resizable" "function buffer; function byteLength; function byteOffset"
"function buffer; function length; function [Symbol.toStringTag]"
"function constructor and function constructor" "function disposed"
"get buffer" "set input"
javascriptcore:
"function get __proto__ and function set __proto__" "function caller and function caller; function arguments and function arguments"
"function get [Symbol.species]" "function get size" "function description"
"function get source; function get flags; function get global" "function input and function input; function $_ and function $_; function $1"
"function get byteLength; function get resizable" "function buffer; function get byteLength; function byteOffset"
"function get buffer; function get length; function get [Symbol.toStringTag]"
"function constructor and function constructor" "function get disposed"
"get buffer" "set input"
test262:
"function get __proto__ and function set __proto__" "function  and function ; function  and function "
"function get [Symbol.species]" "function get size" "function get description"
"function get source; function get flags; function get global" "function get input and function set input; function get $_ and function set $_; function get $1"
"function get byteLength; function get resizable" "function get buffer; function get byteLength; function get byteOffset"
"function get buffer; function get length; function get [Symbol.toStringTag]"
"function get constructor and function set constructor" "function get disposed"
"get buffer" "set input"
*/
