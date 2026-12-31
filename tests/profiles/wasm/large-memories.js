// not yet: v8, spidermonkey, javascriptcore
// 64-bit memories of 262,145 pages, one more than the WebAssembly JavaScript Interface allows "during runtime" (§8), with a RuntimeError. A module may declare up to
// 2^37 - 1 pages (§8). (module (memory i64 262145))
const bytes = Uint8Array.of(0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, 5, 5, 1, 4, 0x81, 0x80, 0x10);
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
log(attempt(() => new WebAssembly.Memory({ address: "i64", initial: 262145n })));
log(attempt(() => new WebAssembly.Memory({ address: "i64", initial: 0n }).grow(262145n)));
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
"RangeError"
"RangeError"
"RangeError"
test262:
throws ReferenceError
*/
