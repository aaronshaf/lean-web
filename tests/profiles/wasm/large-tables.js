// not yet: v8, spidermonkey, javascriptcore
// Tables of more than 10,000,000 entries, the limit of the WebAssembly JavaScript Interface (§8): a module with one is rejected with a CompileError, and `new
// Table` throws a RangeError when the allocation fails (§5.4), where §8 has a RuntimeError for a limit that is exceeded "during runtime".
const entries = [0x81, 0xad, 0xe2, 0x04];
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 4, 7, 1, 0x70, 0, ...entries);
const attempt = (f) => {
  try {
    return typeof f();
  } catch (e) {
    return e.name;
  }
};
log(WebAssembly.validate(bytes));
log(attempt(() => new WebAssembly.Module(bytes)));
log(attempt(() => new WebAssembly.Instance(new WebAssembly.Module(bytes))));
log(attempt(() => new WebAssembly.Table({ element: "anyfunc", initial: 10000001 })));
log(attempt(() => new WebAssembly.Table({ element: "anyfunc", initial: 1 }).grow(10000000)));
/* v8:
false
"CompileError"
"CompileError"
"RangeError"
"RangeError"
spidermonkey:
true
"object"
"RuntimeError"
"RuntimeError"
"RangeError"
javascriptcore:
true
"object"
"LinkError"
"RangeError"
"RangeError"
test262:
throws ReferenceError
*/
