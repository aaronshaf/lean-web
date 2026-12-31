// not yet: v8, spidermonkey, javascriptcore
// A legacy `try` in one module with what is newer. The document on legacy exceptions has no such module: with an instruction of its own there is nothing after release 3.0
// in the binary format, and no `try_table`. The three modules have a function with `try end` and then a fence, a shared memory beside it, and a `try_table` in it.
const isValid = (...bytes) => WebAssembly.validate(Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 1, 4, 1, 0x60, 0, 0, 3, 2, 1, 0, ...bytes));
log(isValid(10, 10, 1, 8, 0, 6, 0x40, 11, 0xfe, 3, 0, 11));
log(isValid(5, 4, 1, 3, 1, 1, 10, 7, 1, 5, 0, 6, 0x40, 11, 11));
log(isValid(10, 11, 1, 9, 0, 6, 0x40, 0x1f, 0x40, 0, 11, 11, 11));
/* v8, javascriptcore:
true
true
false
spidermonkey:
true
true
true
test262:
throws ReferenceError
*/
