// not yet: v8, spidermonkey, javascriptcore
// An element segment whose type is a number type. By the core specification (Modules, Element Segments; Binary Format, Belem) the elements have a
// reference type, so the last three modules are malformed. (module (elem funcref)), then the same with i32: a passive segment without elements,
// one with (i32.const 0), and a declarative one.
const take = (hex) => WebAssembly.validate(Uint8Array.from(hex.match(/\w\w/g), (x) => parseInt(x, 16)));
log(take('0061736d01000000090401057000'));
log(take('0061736d01000000090401057f00'));
log(take('0061736d01000000090701057f0141000b'));
log(take('0061736d01000000090401077f00'));
/* v8:
true
true
true
true
spidermonkey, javascriptcore:
true
false
false
false
test262:
throws ReferenceError
*/
