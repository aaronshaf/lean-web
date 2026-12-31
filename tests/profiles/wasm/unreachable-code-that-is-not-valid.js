// not yet: v8, spidermonkey, javascriptcore
// Code that is never reached and has operands of the wrong type. By the core specification (Validation Algorithm) only an operand that is missing can be of any
// type. Behind `unreachable` are: i64.const 0, i32.add; then `br_on_cast 0 anyref i31ref` in a block with an i32 for its result.
const isValid = (...code) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, 10, code.length + 4, 1, code.length + 2, 0, ...code, 11));
log(isValid(0, 0x42, 0, 0x6a, 0x1a));
log(isValid(2, 0x7f, 0, 0xfb, 0x18, 3, 0, 0x6e, 0x6c, 0, 11, 0x1a));
/* v8, spidermonkey:
false
false
javascriptcore:
true
true
test262:
throws ReferenceError
*/
